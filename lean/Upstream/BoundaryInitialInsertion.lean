import StiebitzOverfull.BoundaryRerouteSelection
import Upstream.BoundarySwitchProof
import Mathlib.Algebra.Order.Floor.Semiring

/-! Initial insertion on the detached boundary graph. The checked large-link
hypotheses give a common choice at the two ends of the missing copy. -/

namespace Stiebitz.Multigraph

open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E) {k q μ : ℕ} (labels : V → Option (Fin k))

theorem initial_boundary_colouring_after_detachment (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (h : G.BoundarySwitchHypotheses labels (boundaryEdgeFraction : ℝ) q)
    (e : E) (C : G.ColouringOn (univ.erase e) q) (marked : Finset (Fin q)) (target : Fin k → ℕ)
    (hmarked : marked.card ≤ 2)
    (hspare : ∀ u, labels u = none → G.Incides u e → ∀ j, j ∉ C.coloursAt u → j ∈ marked)
    (hprior : ∀ i j, j ∉ marked → C.coveredCount j (labelledBlock labels i) % 2 = target i % 2) :
    ∃ d : E → Fin q, G.ProperColoring d ∧ ∃ marked' : Finset (Fin q),
      marked ⊆ marked' ∧ marked'.card ≤ 3 ∧
      (∀ u, labels u = none → ∀ j, ∃ f, G.Incides u f ∧ d f = j) ∧
      ∀ i j, j ∉ marked' → G.boundaryCoverCount labels d j i % 2 = target i % 2 := by
  let a : ℝ := boundaryEdgeFraction
  let b : ℕ := ⌊41 * a * (q : ℝ)⌋₊
  have ha : 0 ≤ a := Rat.cast_nonneg.mpr boundaryEdgeFraction_pos.le
  have ha' : a ≤ 1 / 1000 := by
    have hα : boundaryEdgeFraction ≤ 1 / 1000 := by
      unfold boundaryEdgeFraction boundarySwitchWeight
      linarith only [boundaryReserveFraction_le_one]
    have hα' := (Rat.cast_le (K := ℝ)).mpr hα
    push_cast at hα'
    exact hα'
  have hq : (720 : ℝ) < q := by
    have hμ' : (1 : ℚ) ≤ μ := by exact_mod_cast hμ
    have h := (boundaryDegreeRatio_gt_720.trans_le hD).trans_le
      (div_le_self (Nat.cast_nonneg q : (0 : ℚ) ≤ q) hμ')
    exact_mod_cast h
  have hb : (b : ℝ) ≤ 41 * a * q := Nat.floor_le (by positivity)
  have hroom : 2 * (b + 1) < q := by
    have hlim := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    have ht : 2 * ((b : ℝ) + 1) < q := by nlinarith only [hb, hlim, hq]
    exact_mod_cast ht
  have hends (u : V) (hu : G.Incides u e) :
      G.degree u ≤ b ∨
        (G.degree u = q ∧ ((G.incidentEdges u).filter (fun f => ¬ G.privateAt u f)).card ≤ b ∧
        ∀ j, j ∉ C.coloursAt u → j ∈ marked) := by
    by_cases hU : labels u = none
    · right
      refine ⟨h.saturated u hU, ?_, hspare u hU hu⟩
      have hsub : (G.incidentEdges u).filter (fun f => ¬ G.privateAt u f) ⊆
          G.boundaryOutsideLargeLinks labels a q u := by
        intro f hf
        obtain ⟨hinc, hp⟩ := mem_filter.mp hf
        simp only [boundaryOutsideLargeLinks, mem_filter]
        refine ⟨hinc, ?_⟩
        rintro ⟨i, hi, hL⟩
        obtain ⟨v, hv, he⟩ := (G.mem_boundaryLinkCopies labels).mp hi
        exact hp ⟨v, he, (h.privateEnds u i v f hU hv he hL).le⟩
      have hs : ((((G.incidentEdges u).filter (fun f => ¬ G.privateAt u f)).card : ℕ) : ℝ) ≤
          ((G.boundaryOutsideLargeLinks labels a q u).card : ℝ) := by exact_mod_cast card_le_card hsub
      exact Nat.le_floor (hs.trans (h.fewOutside u hU))
    · left
      apply Nat.le_floor
      have hl := h.labelledDegree u hU
      have hp : 0 ≤ a * (q : ℝ) := by positivity
      nlinarith only [hl, hp]
  obtain ⟨d, hd, marked', hold, hcount, hsame⟩ :=
    G.initial_boundary_colouring_of_endpoint_bounds e C marked hroom hmarked hends
  refine ⟨d, hd, marked', hold, hcount, ?_, ?_⟩
  · intro u hu j
    let D : G.ColouringOn univ q := ⟨fun f => d f, (G.onEdgesEmbedding univ).properColoring hd⟩
    have hdeg : (G.onEdges (univ : Finset E)).degree u = q := by
      rw [G.onEdges_degree, inter_univ, ← degree]
      exact h.saturated u hu
    obtain ⟨f, hf, hj⟩ := D.mem_coloursAt.mp (D.coverage_of_full_degree hdeg j)
    exact ⟨f, hf, hj⟩
  · intro i j hj
    have hcover : G.boundaryCoverCount labels d j i = C.coveredCount j (labelledBlock labels i) := by
      unfold boundaryCoverCount ColouringOn.coveredCount
      apply congrArg Finset.card
      ext v
      simp only [mem_filter, mem_univ, true_and, labelledBlock, hsame j hj v]
    rw [hcover]
    exact hprior i j (fun hm => hj (hold hm))

#audit_mathlib_axioms initial_boundary_colouring_after_detachment

end Stiebitz.Multigraph
