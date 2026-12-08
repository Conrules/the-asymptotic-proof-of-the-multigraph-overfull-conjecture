import Upstream.BoundaryFinishCrossing

/-! Physical edge inventories omitted by the exceptional assignment and
the merging of the labels. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Multigraph V E) {k q : ℕ} (labels : V → Option (Fin k)) {a : ℝ}

set_option maxHeartbeats 1200000 in
/-- Crossings, ordinary omitted edges at an exceptional vertex, omitted
large private links, and omitted edges with two labelled endpoints give
the inventories used by the three-stage restoration. -/
theorem boundary_return_inventories (hs : G.BoundarySwitchHypotheses labels a q)
    (assigned : V → L) (X : Finset E)
    (hX : ∀ e, e ∈ X ↔ assigned (G.tail e) ≠ assigned (G.head e)) :
    ∃ I₁ I₂ I₃ : Finset E,
      Disjoint X I₁ ∧ ((X ∪ I₁) ∪ I₂) ∪ I₃ = univ ∧
      (∀ e ∈ I₁, ∀ w, G.Incides w e → ((I₁.filter (G.Incides w)).card : ℝ) ≤ 41 * a * q) ∧
      (∀ e ∈ I₂, ∃ u x, G.HasEndpoints u x e ∧ G.degree u ≤ q ∧ G.degree x ≤ 1) ∧
      (∀ e ∈ I₃, ∀ w, G.Incides w e → (G.degree w : ℝ) ≤ a * q) ∧
      ∀ e ∈ I₁ ∪ I₂ ∪ I₃, assigned (G.tail e) = assigned (G.head e) := by
  let big (e : E) := ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e ∧
    G.BoundaryLargeLink labels a q u i
  let exc (e : E) := labels (G.tail e) = none ∨ labels (G.head e) = none
  let I₁ : Finset E := univ.filter fun e => e ∉ X ∧ exc e ∧ ¬ big e
  let I₂ : Finset E := univ.filter fun e => e ∉ X ∧ exc e ∧ big e
  let I₃ : Finset E := univ.filter fun e => e ∉ X ∧ ¬ exc e
  have m₁ (e : E) : e ∈ I₁ ↔ e ∉ X ∧ exc e ∧ ¬ big e := by simp [I₁]
  have m₂ (e : E) : e ∈ I₂ ↔ e ∉ X ∧ exc e ∧ big e := by simp [I₂]
  have m₃ (e : E) : e ∈ I₃ ↔ e ∉ X ∧ ¬ exc e := by simp [I₃]
  have aq : 0 ≤ a * (q : ℝ) := (by norm_num : (0 : ℝ) ≤ 1).trans hs.enoughColours
  refine ⟨I₁, I₂, I₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact disjoint_left.mpr fun e he hf => ((m₁ e).mp hf).1 he
  · ext e
    simp only [mem_union, mem_univ, iff_true, m₁, m₂, m₃]
    by_cases h : e ∈ X <;> by_cases he : exc e <;> by_cases hb : big e <;> simp [h, he, hb]
  · intro _ _ w _
    by_cases hw : labels w = none
    · have hsub : I₁.filter (G.Incides w) ⊆ G.boundaryOutsideLargeLinks labels a q w := by
        intro e he
        have h := mem_filter.mp he
        simp only [boundaryOutsideLargeLinks, mem_filter, G.mem_incidentEdges]
        refine ⟨h.2, ?_⟩
        rintro ⟨i, he', hl⟩
        exact ((m₁ e).mp h.1).2.2 ⟨w, i, hw, (G.mem_boundaryLinkCopies labels).mp he', hl⟩
      exact (by exact_mod_cast card_le_card hsub :
        ((I₁.filter (G.Incides w)).card : ℝ) ≤ (G.boundaryOutsideLargeLinks labels a q w).card).trans
        (hs.fewOutside w hw)
    · have hsub : I₁.filter (G.Incides w) ⊆ G.incidentEdges w := by
        intro e he
        exact G.mem_incidentEdges.mpr (mem_filter.mp he).2
      have hle : ((I₁.filter (G.Incides w)).card : ℝ) ≤ G.degree w := by
        exact_mod_cast card_le_card hsub
      exact hle.trans ((hs.labelledDegree w hw).trans (by nlinarith only [aq]))
  · intro e he
    obtain ⟨u, i, hu, ⟨x, hx, hp⟩, hb⟩ := ((m₂ e).mp he).2.2
    exact ⟨u, x, hp, (hs.saturated u hu).le, (hs.privateEnds u i x e hu hx hp hb).le⟩
  · intro e he w hw
    apply hs.labelledDegree w
    intro hn
    apply ((m₃ e).mp he).2
    rcases hw with ht | hh
    · exact Or.inl (ht ▸ hn)
    · exact Or.inr (hh ▸ hn)
  · intro e he
    apply not_not.mp
    intro h
    have hx := (hX e).mpr h
    simp only [mem_union] at he
    rcases he with (hi | hi) | hi
    · exact ((m₁ e).mp hi).1 hx
    · exact ((m₂ e).mp hi).1 hx
    · exact ((m₃ e).mp hi).1 hx

#audit_mathlib_axioms boundary_return_inventories

end Stiebitz.Multigraph
