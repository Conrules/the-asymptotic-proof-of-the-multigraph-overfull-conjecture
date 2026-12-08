import StiebitzOverfull.PaletteRepairGeometry
import StiebitzOverfull.PaletteRepairDegrees
import StiebitzOverfull.AxiomAudit

/-! Weighted handshake identities for bundle degree rows. They apply to
the intermediate counts of the binary recursion as well as to physical layers. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

open PaletteRepair

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

theorem sum_bundleDegree_shore (shore : Finset V) (count : Sym2 V → ℤ) :
    (∑ v ∈ shore, bundleDegree G.paletteBundleRow count v) =
      ∑ p ∈ G.simpleSupport.edgeFinset, ((shore.filter (fun v => v ∈ p)).card : ℤ) * count p := by
  have row (v : V) : G.paletteBundleRow v =
      G.simpleSupport.edgeFinset.filter (fun p => v ∈ p) := by
    ext p
    change p ∈ G.simpleSupport.incidenceFinset v ↔ _
    rw [G.simpleSupport.mem_incidenceFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    rfl
  simp_rw [bundleDegree, row, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]

theorem sum_bundleDegree_even (count : Sym2 V → ℤ) :
    Even (∑ v, bundleDegree G.paletteBundleRow count v) := by
  have countTwo (p : Sym2 V) (hp : p ∈ G.simpleSupport.edgeFinset) :
      ((univ : Finset V).filter (fun v => v ∈ p)).card = 2 := by
    induction p using Sym2.inductionOn with
    | _ u v =>
      have ha : G.simpleSupport.Adj u v := by
        rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hp
      have hset : (univ.filter fun w => w ∈ s(u,v)) = ({u,v} : Finset V) := by
        ext w
        simp [Sym2.mem_iff]
      rw [hset, Finset.card_pair (G.simpleSupport.ne_of_adj ha)]
  rw [G.sum_bundleDegree_shore]
  have eq : (∑ p ∈ G.simpleSupport.edgeFinset,
      ((univ.filter fun v => v ∈ p).card : ℤ) * count p) =
      2 * ∑ p ∈ G.simpleSupport.edgeFinset, count p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [countTwo p hp]
    norm_num
  rw [eq]
  exact even_two.mul_right _

omit [Fintype V] in
private theorem filter_pair_card_one (A : Finset V) {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    (A.filter (fun v => v ∈ s(x,y))).card = 1 := by
  have hset : (A.filter fun v => v ∈ s(x,y)) = {x} := by
    ext v
    simp only [mem_filter, Sym2.mem_iff, mem_singleton]
    constructor
    · rintro ⟨h, he | rfl⟩
      · exact he
      · exact (hy h).elim
    · intro he
      exact ⟨he.symm ▸ hx, Or.inl he⟩
  rw [hset, card_singleton]

theorem sum_bundleDegree_bipartite (A : Finset V)
    (hgeom : (PaletteGeometry.bipartite A).respects G.simpleSupport.Adj)
    (count : Sym2 V → ℤ) :
    (∑ v ∈ A, bundleDegree G.paletteBundleRow count v) =
      ∑ v ∈ Aᶜ, bundleDegree G.paletteBundleRow count v := by
  rw [G.sum_bundleDegree_shore, G.sum_bundleDegree_shore]
  apply Finset.sum_congr rfl
  intro p hp
  have hc : (A.filter (fun v => v ∈ p)).card = ((Aᶜ).filter (fun v => v ∈ p)).card := by
    induction p using Sym2.inductionOn with
    | _ u v =>
      have ha : G.simpleSupport.Adj u v := by
        rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hp
      have hab := hgeom u v ha
      by_cases hu : u ∈ A
      · have hv := hab.mp hu
        rw [filter_pair_card_one A hu hv]
        have hv' : v ∈ Aᶜ := mem_compl.mpr hv
        have hu' : u ∉ Aᶜ := fun h => (mem_compl.mp h) hu
        simpa only [show s(u, v) = s(v, u) from Sym2.eq_swap] using
          (filter_pair_card_one Aᶜ hv' hu').symm
      · have hv : v ∈ A := by by_contra hv; exact hu (hab.mpr hv)
        have hu' : u ∈ Aᶜ := mem_compl.mpr hu
        have hv' : v ∉ Aᶜ := fun h => (mem_compl.mp h) hv
        rw [filter_pair_card_one Aᶜ hu' hv']
        simpa only [show s(u, v) = s(v, u) from Sym2.eq_swap] using
          filter_pair_card_one A hv hu
  rw [hc]

/-- Signed palette deficits satisfy the ordinary evenness and bipartite
side-balance constraints for every bundle count on the original support. -/
theorem bundle_deficit_balanced (K : PaletteGeometry V)
    (geom : K.respects G.simpleSupport.Adj) {q : ℕ} (P : V → Finset (Fin q))
    (bound : ℝ) (hP : PaletteColourConditions P bound K) (bucket : Finset (Fin q))
    (count : Sym2 V → ℕ) :
    BalancedDeficit K (fun v => ((layerPalette P bucket v).card : ℤ) -
      bundleDegree G.paletteBundleRow (fun e => count e) v) := by
  cases K with
  | ordinary =>
    change Even (∑ v, (((layerPalette P bucket v).card : ℤ) -
      bundleDegree G.paletteBundleRow (fun e => count e) v))
    rw [sum_sub_distrib, ← Nat.cast_sum, sum_layerPalette]
    have hpal : Even (∑ c ∈ bucket, (univ.filter (fun v => c ∈ P v)).card) := by
      induction bucket using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => rw [sum_insert hc]; exact (hP c).1.add ih
    exact ((Int.even_coe_nat _).mpr hpal).sub (G.sum_bundleDegree_even _)
  | bipartite A =>
    change (∑ v ∈ A, (((layerPalette P bucket v).card : ℤ) -
      bundleDegree G.paletteBundleRow (fun e => count e) v)) =
      ∑ v ∈ Aᶜ, (((layerPalette P bucket v).card : ℤ) -
        bundleDegree G.paletteBundleRow (fun e => count e) v)
    simp_rw [sum_sub_distrib, ← Nat.cast_sum]
    have col := sum_congr (s₁ := bucket) rfl (fun c _ => (hP c).1)
    rw [sum_layerPalette, sum_layerPalette, col, G.sum_bundleDegree_bipartite A geom]

#audit_mathlib_axioms sum_bundleDegree_shore
#audit_mathlib_axioms bundle_deficit_balanced

end Stiebitz.Multigraph
