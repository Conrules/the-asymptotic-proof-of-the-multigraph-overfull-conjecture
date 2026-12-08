import Upstream.BoundaryLeafReserve
import Upstream.BoundaryInitialPhysical

/-! Initial colouring and distinguished-leaf geometry for the nonambient
boundary lemma. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E) {k q μ : ℕ} (labels : V → Option (Fin k))

set_option maxHeartbeats 1000000 in
/-- The initial colouring and degree rows on the exact detached graph of the
nonambient lemma. -/
theorem boundaryBasic_initial_ready (hk : k ≤ 4) (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hdeg : G.maxDegree ≤ q) (hcap : G.maxMultiplicity ≤ μ) (hN : (G.order : ℚ) ≤ 5 * ((q : ℚ) / μ))
    (hsmall : ((exceptionalVertices univ labels).card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ))
    (hdense : G.BoundaryBlocksDense q labels)
    (herase : ∃ e : E, (G.onEdges (univ.erase e)).EdgeColorable q) :
    let J := G.privateLeafBoundary q univ labels
    let lab := G.boundaryFinLabel (q := q) univ labels
    let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
    let H := J.privatizeEnds (J.boundaryDetachSide lab D)
    let det := J.boundaryBalanceLabels lab D (Fin.last k)
    let target := boundaryFinTarget univ labels
    G.BoundaryFinEstimates univ labels q μ ∧
      H.BoundarySwitchHypotheses det (boundaryEdgeFraction : ℝ) q ∧
      (∀ i, (∑ v ∈ labelledBlock det i, H.degree v) % 2 = (q * target i) % 2) ∧
      H.BoundaryInitialReady det q target := by
  let J := G.privateLeafBoundary q univ labels
  let lab := G.boundaryFinLabel (q := q) univ labels
  let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
  let H := J.privatizeEnds (J.boundaryDetachSide lab D)
  let det := J.boundaryBalanceLabels lab D (Fin.last k)
  let target := boundaryFinTarget univ labels
  have hcover : ∀ e, G.tail e ∈ (univ : Finset V) ∨ G.head e ∈ univ := fun _ => Or.inl (mem_univ _)
  have hlow : ∀ v ∉ (univ : Finset V), (G.degree v : ℚ) ≤ boundaryTolerance * q :=
    fun _ hv => (hv (mem_univ _)).elim
  have hout : ∀ v ∉ (univ : Finset V), labels v = none := fun _ hv => (hv (mem_univ _)).elim
  have horder : ((univ : Finset V).card : ℚ) ≤ 5 * ((q : ℚ) / μ) := by simpa [order] using hN
  have hest := G.boundaryFin_estimates univ labels hμ hdeg hD hdense hcover hlow horder hsmall hout hcap
  have one : 1 ≤ (boundaryEdgeFraction : ℝ) * q := by
    exact_mod_cast one_le_boundaryEdgeFraction_mul_budget hμ hD
  have hswitch : H.BoundarySwitchHypotheses det (boundaryEdgeFraction : ℝ) q :=
    J.boundaryDetach_switch_hypotheses lab (Fin.last k) one (by omega) hest.full hest.low hest.mult hest.small
  refine ⟨hest, hswitch, ?_, G.privateLeafBoundary_initial_ready univ labels hk hμ hD hdeg
    hcover hout hest herase⟩
  intro i
  have heq : (∑ v ∈ labelledBlock det i, H.degree v) = ∑ v ∈ labelledBlock lab i, J.degree v := by
    convert J.boundaryDetach_sum_degree lab D (Fin.last k) (J.boundaryLargeCopies_hubs lab) i using 3
  change (∑ v ∈ labelledBlock det i, H.degree v) % 2 = (q * target i) % 2
  rw [heq]
  exact hest.rows i

omit [DecidableEq E] in
private theorem boundaryBasic_last_is_leaf {v : V ⊕ G.PrivateLeaves q univ}
    (hv : G.boundaryFinLabel (q := q) univ labels v = some (Fin.last k)) :
    ∃ w : G.PrivateLeaves q univ, v = .inr w := by
  cases v with
  | inl u =>
    cases hu : labels u with
    | none => simp [boundaryFinLabel, boundaryFullLabel, hu] at hv
    | some i => simp [boundaryFinLabel, boundaryFullLabel, hu, (Fin.castSucc_lt_last i).ne] at hv
  | inr w => exact ⟨w, rfl⟩

omit [DecidableEq E] in
/-- Each vertex of the last label is an actual private leaf when the exterior
is the full original graph. -/
theorem boundaryBasic_last_degree {v : V ⊕ G.PrivateLeaves q univ}
    (hv : G.boundaryFinLabel (q := q) univ labels v = some (Fin.last k)) :
    (G.privateLeafBoundary q univ labels).degree v ≤ 1 := by
  obtain ⟨w, rfl⟩ := G.boundaryBasic_last_is_leaf labels hv
  exact ((G.withPrivateLeaves q univ).onEdges_degree_le _ (.inr w)).trans_eq
    (G.withPrivateLeaves_degree_leaf q univ w)

omit [DecidableEq E] in
private theorem boundaryBasic_last_link_slot {u : V}
    {e : ↥((G.withPrivateLeaves q univ).boundaryCopies (Sum.elim labels (fun _ => none)))}
    (he : (G.privateLeafBoundary q univ labels).BoundaryLink
      (G.boundaryFinLabel (q := q) univ labels) (.inl u) (Fin.last k) e) :
    ∃ slot : CrossSlot (G.privateLeafSlot q univ), e.val = .inr (.inr slot) ∧ slot.1 = u ∧ slot.2.1.1 = u := by
  obtain ⟨v, hv, hends⟩ := he
  obtain ⟨w, rfl⟩ := G.boundaryBasic_last_is_leaf labels hv
  change (G.withPrivateLeaves q univ).HasEndpoints (.inl u) (.inr w) e.val at hends
  cases h : e.val with
  | inl f =>
    rw [h] at hends
    simp [withPrivateLeaves, joinWithSlots, HasEndpoints] at hends
  | inr f =>
    cases f with
    | inl d => nomatch d
    | inr slot =>
      rw [h] at hends
      have hslot : slot.1 = u ∧ slot.2.1 = w := by
        simpa [withPrivateLeaves, joinWithSlots, HasEndpoints] using hends
      have hfirst := hslot.1
      have howner : slot.2.1.1 = u := by
        have hi := slot.2.2.isLt
        by_contra hn
        simp [privateLeafSlot, hfirst, hn] at hi
      exact ⟨slot, rfl, hfirst, howner⟩

omit [DecidableEq E] in
/-- The original hypothesis of one missing colour at an exceptional vertex
means that its last-label link has at most one boundary copy. -/
theorem boundaryBasic_last_link_cap
    (missing : ∀ u ∈ exceptionalVertices univ labels, q - G.degree u ≤ 1)
    (v : V ⊕ G.PrivateLeaves q univ) (hv : G.boundaryFinLabel (q := q) univ labels v = none) :
    ((G.privateLeafBoundary q univ labels).boundaryLinkCopies
      (G.boundaryFinLabel (q := q) univ labels) v (Fin.last k)).card ≤ 1 := by
  have hv' := (G.boundaryFinLabel_none_iff univ labels v).mp hv
  unfold oldLift at hv'
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hv'
  let J := G.privateLeafBoundary q univ labels
  let lab := G.boundaryFinLabel (q := q) univ labels
  have cap := missing u hu
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨⟨v, ⟨w, wi⟩, pi⟩, heq, hv, hw⟩ := G.boundaryBasic_last_link_slot labels ((J.mem_boundaryLinkCopies lab).mp he)
  obtain ⟨⟨v', ⟨w', wi'⟩, pi'⟩, hfq, hv', hw'⟩ := G.boundaryBasic_last_link_slot labels ((J.mem_boundaryLinkCopies lab).mp hf)
  dsimp only at hv hw hv' hw'
  subst v w v' w'
  have hi : wi = wi' := by
    apply Fin.ext
    have h₁ := wi.isLt
    have h₂ := wi'.isLt
    simp only [mem_univ, if_true] at h₁ h₂
    omega
  subst wi'
  have hj : pi = pi' := by
    apply Fin.ext
    have h₁ := pi.isLt
    have h₂ := pi'.isLt
    simp [privateLeafSlot] at h₁ h₂
    omega
  subst pi'
  exact Subtype.ext (heq.trans hfq.symm)

omit [DecidableEq E] in
/-- On the detached basic boundary, links to the last label still have at
most one edge per exceptional vertex, and its real ports have degree at most
one. -/
theorem boundaryBasic_detached_last_geometry
    (missing : ∀ u ∈ exceptionalVertices univ labels, q - G.degree u ≤ 1) :
    let J := G.privateLeafBoundary q univ labels
    let lab := G.boundaryFinLabel (q := q) univ labels
    let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
    let H := J.privatizeEnds (J.boundaryDetachSide lab D)
    let det := J.boundaryBalanceLabels lab D (Fin.last k)
    (∀ v, det v = some (Fin.last k) → H.degree v ≤ 1) ∧
      (∀ u, det u = none → (H.boundaryLinkCopies det u (Fin.last k)).card ≤ 1) := by
  let J := G.privateLeafBoundary q univ labels
  let lab := G.boundaryFinLabel (q := q) univ labels
  let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
  let side := J.boundaryDetachSide lab D
  let H := J.privatizeEnds side
  let det := J.boundaryBalanceLabels lab D (Fin.last k)
  have hubs := J.boundaryLargeCopies_hubs lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
  change (∀ v, det v = some (Fin.last k) → H.degree v ≤ 1) ∧ _
  constructor
  · intro v hv
    cases v with
    | inr w => exact J.privatized_private_degree_le_one side w
    | inl w =>
      have hw : lab w = some (Fin.last k) := hv
      have hdeg : J.degree w ≤ 1 := G.boundaryBasic_last_degree labels hw
      refine (card_le_card ?_).trans hdeg
      intro e he
      have he' := H.mem_incidentEdges.mp he
      apply J.mem_incidentEdges.mpr
      cases hs : side e with
      | none => simpa [H, privatizeEnds, Incides, hs] using he'
      | some b =>
        cases b
        · exact Or.inr (by simpa [H, privatizeEnds, Incides, hs] using he')
        · exact Or.inl (by simpa [H, privatizeEnds, Incides, hs] using he')
  · intro u hu
    obtain ⟨v, rfl, hv⟩ := (J.boundaryBalanceLabels_none_iff lab D (Fin.last k) hubs u).mp hu
    change (H.boundaryLinkCopies det (.inl v) (Fin.last k)).card ≤ 1
    rw [J.boundaryDetach_linkCopies lab D (Fin.last k) hubs hv]
    exact G.boundaryBasic_last_link_cap labels missing v hv

#audit_mathlib_axioms boundaryBasic_initial_ready
#audit_mathlib_axioms boundaryBasic_last_degree
#audit_mathlib_axioms boundaryBasic_last_link_cap
#audit_mathlib_axioms boundaryBasic_detached_last_geometry

end Stiebitz.Multigraph
