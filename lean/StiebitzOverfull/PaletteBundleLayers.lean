import StiebitzOverfull.PaletteLayerCompletion
import StiebitzOverfull.AxiomAudit

/-! Convert the repaired per-bundle counts into a partition of the original
edge copies and transfer the degree and support bounds to the actual layers. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Multigraph

variable {V E J : Type} [DecidableEq V] [Fintype E] (G : Multigraph V E)

/-- The unordered endpoints of a physical edge copy. -/
def paletteBundle (e : E) : Sym2 V := s(G.tail e, G.head e)

theorem mem_paletteBundle (v : V) (e : E) : v ∈ G.paletteBundle e ↔ G.Incides v e :=
  G.mem_supportEdge_iff

noncomputable def paletteBundleCopies (p : Sym2 V) : Finset E :=
  univ.filter (fun e => G.paletteBundle e = p)

theorem paletteBundleCopies_mk (u v : V) :
    G.paletteBundleCopies s(u, v) = G.edgesBetween u v := by
  ext e
  rw [G.mem_edgesBetween]
  unfold paletteBundleCopies
  rw [mem_filter]
  simp only [mem_univ, true_and]
  exact Sym2.eq_iff

theorem paletteBundleCopies_card (u v : V) :
    (G.paletteBundleCopies s(u, v)).card = G.multiplicity u v := by
  rw [G.paletteBundleCopies_mk, multiplicity]

variable [Fintype V]

/-- The bundle incidence row contains exactly the support neighbors. -/
noncomputable def paletteBundleRow (v : V) : Finset (Sym2 V) :=
  G.simpleSupport.incidenceFinset v

theorem mem_paletteBundleRow_mk (u v x : V) :
    s(u, v) ∈ G.paletteBundleRow x ↔ 0 < G.multiplicity u v ∧ (u = x ∨ v = x) := by
  rw [paletteBundleRow, SimpleGraph.mem_incidenceFinset]
  change (s(u, v) ∈ G.simpleSupport.edgeSet ∧ x ∈ s(u,v)) ↔ _
  rw [SimpleGraph.mem_edgeSet, Sym2.mem_iff]
  exact and_congr_right (fun _ => or_congr eq_comm eq_comm)

variable [DecidableEq E]

theorem paletteBundle_row_degree (copies : Finset E) (v : V) :
    (G.onEdges copies).degree v =
      ∑ p ∈ G.paletteBundleRow v, (copies.filter (fun e => G.paletteBundle e = p)).card := by
  classical
  rw [G.onEdges_degree]
  have maps : ∀ e ∈ G.incidentEdges v ∩ copies, G.paletteBundle e ∈ G.paletteBundleRow v := by
    intro e he
    change (G.supportEdge e).val ∈ G.simpleSupport.incidenceFinset v
    exact (G.simpleSupport.mem_incidenceFinset v _).mpr ⟨(G.supportEdge e).property,
      (G.mem_paletteBundle v e).mpr (G.mem_incidentEdges.mp (mem_inter.mp he).1)⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro p hp
  congr 1
  ext e
  simp only [mem_filter, mem_inter]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · rintro ⟨he, rfl⟩
    exact ⟨⟨G.mem_incidentEdges.mpr ((G.mem_paletteBundle v e).mp
      ((G.simpleSupport.mem_incidenceFinset v _).mp hp).2), he⟩, rfl⟩

theorem paletteBundle_total_degree (v : V) :
    G.degree v = ∑ p ∈ G.paletteBundleRow v, (G.paletteBundleCopies p).card := by
  have h := G.paletteBundle_row_degree univ v
  rw [G.onEdges_degree, inter_univ] at h
  exact h

variable [Fintype J] [DecidableEq J]

/-- Exact per-bundle counts can be realized without changing any edge
identifier. The degree and multiplicity formulas are for the actual
edge-restricted multigraphs. -/
theorem exists_paletteBundle_layers (counts : J → Sym2 V → ℕ)
    (total : ∀ p, (∑ j, counts j p) = (G.paletteBundleCopies p).card) :
    ∃ layer : E → J, let copies (j : J) := univ.filter (fun e => layer e = j)
      (univ.biUnion copies = (univ : Finset E)) ∧
      (∀ i j, i ≠ j → Disjoint (copies i) (copies j)) ∧
      (∀ j p, ((copies j).filter (fun e => G.paletteBundle e = p)).card = counts j p) ∧
      (∀ j v, (G.onEdges (copies j)).degree v = ∑ p ∈ G.paletteBundleRow v, counts j p) ∧
      ∀ j u v, (G.onEdges (copies j)).multiplicity u v = counts j s(u, v) := by
  classical
  let Unordered := Sym2 V
  let per (p : Unordered) : {e : E // G.paletteBundle e = p} ≃ (Σ j, Fin (counts j p)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [total]
      exact Fintype.card_of_subtype _ (by simp [paletteBundleCopies]))
  let encode : E ≃ (Σ (p : Unordered) (j : J), Fin (counts j p)) :=
    (Equiv.sigmaFiberEquiv G.paletteBundle).symm.trans (Equiv.sigmaCongrRight per)
  let layer (e : E) : J := (encode e).2.1
  let copies (j : J) : Finset E := univ.filter (fun e => layer e = j)
  have first (e : E) : (encode e).1 = G.paletteBundle e := rfl
  have num (j : J) (p : Unordered) :
      ((copies j).filter (fun e => G.paletteBundle e = p)).card = counts j p := by
    let S := (copies j).filter (fun e => G.paletteBundle e = p)
    let f (i : Fin (counts j p)) : S :=
      ⟨encode.symm ⟨p, j, i⟩, by
        have h := encode.apply_symm_apply ⟨p, j, i⟩
        have ha : G.paletteBundle (encode.symm ⟨p, j, i⟩) = p :=
          (first _).symm.trans (congrArg Sigma.fst h)
        have hb : layer (encode.symm ⟨p, j, i⟩) = j :=
          congrArg (fun w : Σ (x : Unordered) (l : J), Fin (counts l x) => w.2.1) h
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hb⟩, ha⟩⟩
    have injective : Function.Injective f := by
      intro i i' eq
      have hval := congrArg (fun e : ↥S => e.val) eq
      change encode.symm ⟨p, j, i⟩ = encode.symm ⟨p, j, i'⟩ at hval
      have h := encode.symm.injective hval
      exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
    have surjective : Function.Surjective f := by
      intro e
      have hb := (mem_filter.mp (mem_filter.mp e.property).1).2
      have hp := (mem_filter.mp e.property).2
      have he := encode.symm_apply_apply e.val
      rcases h : encode e.val with ⟨p', j', n⟩
      have h₁ : p' = p := (congrArg Sigma.fst h).symm.trans ((first _).trans hp)
      have h₂ : j' = j :=
        (congrArg (fun w : Σ (x : Unordered) (l : J), Fin (counts l x) => w.2.1) h).symm.trans hb
      subst p'
      subst j'
      rw [h] at he
      exact ⟨n, Subtype.ext he⟩
    simpa only [Fintype.card_fin, Fintype.card_coe, S] using
      (Fintype.card_congr (Equiv.ofBijective f ⟨injective, surjective⟩)).symm
  refine ⟨layer, ?_, ?_, num, ?_, ?_⟩
  · ext e
    exact ⟨fun _ => mem_univ _, fun _ => mem_biUnion.mpr ⟨layer e, mem_univ _, by simp⟩⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro e hi hj
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · intro j v
    rw [G.paletteBundle_row_degree]
    exact sum_congr rfl (fun p _ => num j p)
  · intro j u v
    rw [G.onEdges_multiplicity, ← G.paletteBundleCopies_mk]
    rw [show G.paletteBundleCopies s(u, v) ∩ copies j =
      (copies j).filter (fun e => G.paletteBundle e = s(u, v)) by
        ext e; simp [paletteBundleCopies, and_comm]]
    exact num j s(u, v)

#audit_mathlib_axioms exists_paletteBundle_layers

end Stiebitz.Multigraph
