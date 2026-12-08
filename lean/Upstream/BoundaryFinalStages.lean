import Upstream.BoundaryDetachDegreeSum

/-! The final stages of Appendix B on the same physical edge copies.
Once the merged labels have the correct parity, restore the individual
labels, balance the colour sizes, and return all large-link endpoints. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E) {k q μ : ℕ} (labels : V → Option (Fin k)) (anchor : Fin k)

theorem boundary_finish_from_combined_parity (hk : k ≤ 5) (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (full : ∀ u, labels u = none → G.degree u = q)
    (low : ∀ v, labels v ≠ none → (G.degree v : ℝ) ≤ (boundaryEdgeFraction : ℝ) * q)
    (mult : G.maxMultiplicity ≤ μ)
    (small : (μ : ℝ) * (univ.filter fun v => labels v = none).card ≤ (boundaryEdgeFraction : ℝ) * q)
    (fewEdges : (μ : ℝ) * Fintype.card E ≤ (boundaryEdgeFraction : ℝ) * (q : ℝ)^2)
    (target : Fin k → ℕ) (f : E → Fin q) :
    let D := G.boundaryLargeCopies labels (a := (boundaryEdgeFraction : ℝ)) (q := q)
    let J := G.privatizeEnds (G.boundaryDetachSide labels D)
    let lab := G.boundaryBalanceLabels labels D anchor
    let Q := G.boundarySwitchGraph labels (boundaryEdgeFraction : ℝ) q
    J.ProperColoring f →
    (∀ i, (∑ v ∈ labelledBlock labels i, G.degree v) % 2 = (q * target i) % 2) →
    (∀ j x, (∑ i ∈ univ.filter (fun i => Q.Reachable j i), J.boundaryCoverCount lab f x i) % 2 =
      (∑ i ∈ univ.filter (fun i => Q.Reachable j i), target i) % 2) →
    ∃ g : E → Fin q, G.ProperColoring g ∧
      (∀ u, labels u = none → ∀ x, ∃ e, G.Incides u e ∧ g e = x) ∧
      (∀ i x, G.boundaryCoverCount labels g x i % 2 = target i % 2) ∧
      ∀ x, ((univ.filter fun e => g e = x).card : ℝ) ≤ (Fintype.card E : ℝ) / q + 5 := by
  let D := G.boundaryLargeCopies labels (a := (boundaryEdgeFraction : ℝ)) (q := q)
  let J := G.privatizeEnds (G.boundaryDetachSide labels D)
  let lab := G.boundaryBalanceLabels labels D anchor
  let Q := G.boundarySwitchGraph labels (boundaryEdgeFraction : ℝ) q
  dsimp only
  intro proper rows merged
  have one : 1 ≤ (boundaryEdgeFraction : ℝ) * q := by
    exact_mod_cast one_le_boundaryEdgeFraction_mul_budget hμ hD
  have qpos : 0 < q := Nat.pos_of_ne_zero (fun h => by
    have bad : (1 : ℝ) ≤ 0 := by simpa [h] using one
    exact (not_le_of_gt zero_lt_one) bad)
  have hubs : ∀ e ∈ D, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e :=
    G.boundaryLargeCopies_hubs labels
  have hs : J.BoundarySwitchHypotheses lab (boundaryEdgeFraction : ℝ) q :=
    G.boundaryDetach_switch_hypotheses labels anchor one hk full low mult small
  have same : J.boundarySwitchGraph lab (boundaryEdgeFraction : ℝ) q = Q :=
    G.boundaryDetach_switchGraph labels D anchor hubs
  have detachedRows (i : Fin k) :
      (∑ v ∈ univ.filter (fun v => lab v = some i), J.degree v) % 2 = (q * target i) % 2 := by
    change (∑ v ∈ labelledBlock lab i, J.degree v) % 2 = _
    have heq : (∑ v ∈ labelledBlock lab i, J.degree v) =
        ∑ v ∈ labelledBlock labels i, G.degree v := by
      convert G.boundaryDetach_sum_degree labels D anchor hubs i using 3
    rw [heq]
    exact rows i
  obtain ⟨f', hp', corrected⟩ := J.boundary_restore_original_parities lab hs target detachedRows proper (by
    rw [same]
    exact merged)
  have properCFS : J.toCFS.Proper f' := by
    intro v e e' he he' h
    by_contra ne
    exact hp' ne ⟨v, (J.toCFS_incident v e).mp he, (J.toCFS_incident v e').mp he'⟩ h
  have cov : ∀ u, labels u = none → ∀ x, ∃ e, G.Incides u e ∧ f' e = x := by
    intro u hu x
    have full' : J.toCFS.degree (Sum.inl u) = q := by
      rw [J.toCFS_degree]
      exact hs.saturated (.inl u) hu
    obtain ⟨e, he, hf'⟩ := Overfull.V64.Kempe.hit_of_full ⟨f', properCFS⟩ full' x
    exact ⟨e, ((G.boundaryDetach_inl_incides_iff labels D hubs u e).mp
      ((J.toCFS_incident (.inl u) e).mp he)).1, hf'⟩
  have hrest : ∀ i x, G.toCFS.detachedCover labels D f' x i % 2 = target i % 2 := by
    intro i x
    rw [← G.boundaryBalance_cover_toCFS labels D anchor hubs, J.toCFS_coverCount_eq lab]
    exact corrected i x
  obtain ⟨g, hg, hgCov, hgParity, hgSize⟩ := G.balance_and_restore_boundary_connections
    labels D anchor hk qpos hμ hD hubs (fun u i hu e he hl => G.boundaryLargeCopies_large labels hu he hl)
    low mult fewEdges f' hp' cov target hrest
  refine ⟨g, hg, hgCov, fun i x => ?_, hgSize⟩
  have heq : G.boundaryCoverCount labels g x i =
      ((labelledBlock labels i).filter (fun v => ∃ e, G.Incides v e ∧ g e = x)).card := by
    unfold boundaryCoverCount
    congr 1
    ext v
    simp [labelledBlock]
  rw [heq]
  exact hgParity x i

#audit_mathlib_axioms Stiebitz.Multigraph.boundary_finish_from_combined_parity

end Stiebitz.Multigraph
