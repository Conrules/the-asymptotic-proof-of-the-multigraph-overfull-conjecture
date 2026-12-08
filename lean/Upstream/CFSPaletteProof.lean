import Upstream.CFSMultigraphBridge
import StiebitzOverfull.PaletteUniformReduction
import StiebitzOverfull.WalkBridge
import StiebitzOverfull.AxiomAudit
import Overfull.V64PaletteTheorem

/-! Translate the rechecked upstream palette theorem to the exact statements
of Appendices A.2 and A.3 in the local edge-copy model. -/

open Finset
open scoped Classical

namespace Stiebitz

namespace PaletteGeometry

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The two independently specified upstream shores are complementary in the manuscript. -/
def toCoreShape : PaletteGeometry V → Overfull.CoreShape V
  | .ordinary => .ordinary
  | .bipartite A => .bipartite A Aᶜ

@[simp] theorem toCoreShape_size (K : PaletteGeometry V) : K.toCoreShape.size = K.scale := by
  cases K <;> rfl

@[simp] theorem toCoreShape_admissible (K : PaletteGeometry V) (u v : V) :
    K.toCoreShape.admissible u v ↔ K.admissible u v := by
  cases K <;> simp [toCoreShape, Overfull.CoreShape.admissible, admissible]

theorem toCoreShape_fits {A : V → V → Prop} {H : SimpleGraph V}
    (K : PaletteGeometry V) (h : K.respects A) (hle : ∀ u v, H.Adj u v → A u v) :
    K.toCoreShape.fits H := by
  cases K with
  | ordinary => trivial
  | bipartite S =>
    change Disjoint S Sᶜ ∧ S ∪ Sᶜ = univ ∧ _
    refine ⟨Finset.disjoint_left.mpr (fun v hv hv' => (mem_compl.mp hv') hv), by simp, ?_⟩
    intro u v huv
    have hc : u ∈ S ↔ v ∉ S := h u v (hle u v huv)
    by_cases hu : u ∈ S
    · exact Or.inl ⟨hu, mem_compl.mpr (hc.mp hu)⟩
    · exact Or.inr ⟨mem_compl.mpr hu, by_contra (fun hn => hu (hc.mpr hn))⟩

end PaletteGeometry

private theorem card_sub_filter {V : Type} (S : Finset V) (p : V → Prop) [DecidablePred p] :
    S.card - (S.filter p).card = (S.filter fun v => ¬p v).card := by
  classical
  have hpart : S.filter p ∪ (S.filter fun v => ¬p v) = S := by
    ext v
    simp only [mem_union, mem_filter]
    tauto
  have hdisj : Disjoint (S.filter p) (S.filter fun v => ¬p v) :=
    Finset.disjoint_left.mpr (fun _ h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hpart] at hsum
  omega

private theorem cfsColumns {V : Type} [Fintype V] {q : ℕ}
    {P : V → Finset (Fin q)} (K : PaletteGeometry V) {η : ℝ}
    (h : PaletteColourConditions P (η * K.scale) K) :
    Overfull.V64.Marking.balancedColumns P K.toCoreShape ∧
      Overfull.V64.Marking.columnMissing K.toCoreShape P η := by
  cases K with
  | ordinary =>
    refine ⟨fun i => (h i).1, fun i => ?_⟩
    rw [← card_univ, card_sub_filter]
    convert (h i).2 using 4
    rfl
  | bipartite A =>
    refine ⟨fun i => (h i).1, fun i => ?_⟩
    rw [card_sub_filter, card_sub_filter]
    constructor
    · convert (h i).2.1 using 4
      rfl
    · convert (h i).2.2 using 4
      rfl

namespace Multigraph

variable {V E : Type} [Fintype E] [DecidableEq V] (G : Multigraph V E)

private theorem cfsBundleSupport_adj (u v : V) :
    G.toCFS.bundleSupport.Adj u v ↔ G.simpleSupport.Adj u v := by
  rw [Overfull.V64.Multigraph.bundleSupport, SimpleGraph.fromEdgeSet_adj]
  change (G.toCFS.bundle s(u, v)).Nonempty ∧ u ≠ v ↔ 0 < G.multiplicity u v
  rw [← Finset.card_pos, G.toCFS.bundle_mk]
  change 0 < G.toCFS.multiplicity u v ∧ u ≠ v ↔ _
  rw [G.toCFS_multiplicity]
  exact ⟨And.left, fun h => ⟨h, G.simpleSupport.ne_of_adj h⟩⟩

private theorem cfsHeavyBundleGraph_adj (β : ℝ) (μ : ℕ) (u v : V) :
    (Overfull.V64.Marking.heavyBundleGraph G.toCFS (β * μ)).Adj u v ↔ G.heavyAdj β μ u v := by
  rw [Overfull.V64.Marking.heavyBundleGraph, SimpleGraph.fromEdgeSet_adj]
  change β * μ ≤ ((G.toCFS.bundle s(u, v)).card : ℝ) ∧ u ≠ v ↔ _
  rw [G.toCFS.bundle_mk]
  change β * μ ≤ (G.toCFS.multiplicity u v : ℝ) ∧ u ≠ v ↔ _
  rw [G.toCFS_multiplicity]
  exact and_comm

private theorem exactPalette_of_cfs {q : ℕ} {P : V → Finset (Fin q)}
    (h : Overfull.V64.PaletteRealization G.toCFS P) : G.ExactPaletteColourable P := by
  obtain ⟨colour, proper, realization⟩ := h
  let C : G.ColouringOn univ q := {
    colour e := colour e.val
    proper := by
      intro e f hne hadj
      exact G.proper_of_toCFS proper (Subtype.val_injective.ne hne) hadj }
  refine ⟨C, fun v => ?_⟩
  ext i
  rw [ColouringOn.mem_coloursAt, realization]
  constructor
  · rintro ⟨e, he, hi⟩
    exact ⟨e.val, (G.toCFS_incident v e.val).mpr he, hi⟩
  · rintro ⟨e, he, hi⟩
    exact ⟨⟨e, mem_univ e⟩, (G.toCFS_incident v e).mp he, hi⟩

private theorem exactPalette_zero {P : V → Finset (Fin 0)}
    (h : ∀ v, (P v).card = G.degree v) : G.ExactPaletteColourable P := by
  have hvoid (e : E) : False := by
    have hz : (P (G.tail e)).card = 0 := by
      simpa using (Finset.card_le_univ (P (G.tail e)))
    have hp : 0 < G.degree (G.tail e) :=
      Finset.card_pos.mpr ⟨e, G.mem_incidentEdges.mpr (Or.inl rfl)⟩
    rw [← h, hz] at hp
    exact (Nat.lt_irrefl _) hp
  let C : G.ColouringOn univ 0 := {
    colour e := (hvoid e.val).elim
    proper := fun {e} => (hvoid e.val).elim }
  refine ⟨C, fun v => ?_⟩
  ext i
  exact Fin.elim0 i

end Multigraph

/-- Exact Appendix A.3 from the upstream heavy-bundle palette theorem. -/
theorem uniformMultiplicityPalette_of_cfs
    (theoremCFS : Overfull.V64.MultigraphPrescribedPaletteTheorem) :
    UniformMultiplicityPalette := by
  intro β b hβ hβ1 hb L hodd hL
  let b' : ℝ := min b 1
  have hb' : 0 < b' := lt_min hb zero_lt_one
  obtain ⟨η, hη, M, _, solve⟩ := theoremCFS b' β hb' (min_le_right _ _) hβ hβ1 L hodd hL
  refine ⟨η, M, hη, ?_⟩
  intro V E _ decV _
  have decV_eq : decV = (fun u v : V => Classical.propDecidable (u = v)) := Subsingleton.elim _ _
  subst decV
  intro G K q μ P hμ hcap hM hgeom hwalk hpal
  rcases eq_or_ne q 0 with rfl | hq
  · exact G.exactPalette_zero hpal.size
  let H := Overfull.V64.Marking.heavyBundleGraph G.toCFS (β * μ)
  have hwalk' : Overfull.V64.Marking.walkDensity H K.toCoreShape b' L := by
    intro u v hu
    rw [K.toCoreShape_size, ← walkCount_eq_finsetWalkLength H,
      walkCount_congr_relation H.Adj (G.heavyAdj β μ) (G.cfsHeavyBundleGraph_adj β μ) u L v]
    have hle : b' * (K.scale : ℝ) ^ (L - 1) ≤ b * (K.scale : ℝ) ^ (L - 1) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (Nat.cast_nonneg _) _)
    exact hle.trans (hwalk u v ((K.toCoreShape_admissible u v).mp hu))
  have hmult : G.toCFS.MultiplicityLE μ := by
    intro u v
    rw [G.toCFS_multiplicity]
    exact (G.multiplicity_le_maxMultiplicity u v).trans hcap
  have hfit := K.toCoreShape_fits hgeom (fun u v => (G.cfsBundleSupport_adj u v).mp)
  have ⟨hbalanced, hmissing⟩ := cfsColumns K hpal.colour_limit
  apply G.exactPalette_of_cfs
  exact solve μ q hμ (Nat.pos_of_ne_zero hq) V E G.toCFS P K.toCoreShape hmult hfit
    (by rw [K.toCoreShape_size]; exact hM) hwalk'
    (fun v => (hpal.size v).trans (G.toCFS_degree v).symm)
    (fun v => by rw [K.toCoreShape_size]; exact hpal.vertex_limit v) hbalanced hmissing

theorem uniformMultiplicityPalette_theorem : UniformMultiplicityPalette :=
  uniformMultiplicityPalette_of_cfs Overfull.V64.multigraph_prescribed_palette_theorem

theorem fixedMultiplicityPalette_theorem : FixedMultiplicityPalette :=
  fixedMultiplicityPalette_of_uniform uniformMultiplicityPalette_theorem

#audit_mathlib_axioms Stiebitz.uniformMultiplicityPalette_theorem
#audit_mathlib_axioms Stiebitz.fixedMultiplicityPalette_theorem

end Stiebitz
