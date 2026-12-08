import StiebitzOverfull.BoundaryAssignedCuts
import StiebitzOverfull.BoundaryFinInterface
import Upstream.BoundaryDetachDegreeSum

/-! Transferring the exact cuts of the original boundary to the detached
graph after arbitrary assignments of the exceptional vertices. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

section Detached

variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Multigraph V E) {k : ℕ} (labels : V → Option (Fin k)) (D : Finset E) (anchor : Fin k)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem boundaryDetach_tail_eq_inl (hubs : ∀ e ∈ D, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (e : E) (he : labels (G.tail e) = none) :
    (G.privatizeEnds (G.boundaryDetachSide labels D)).tail e = .inl (G.tail e) :=
  ((G.boundaryDetach_endpoints_at_hub labels D hubs he e).1).mpr rfl

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem boundaryDetach_head_eq_inl (hubs : ∀ e ∈ D, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (e : E) (he : labels (G.head e) = none) :
    (G.privatizeEnds (G.boundaryDetachSide labels D)).head e = .inl (G.head e) :=
  ((G.boundaryDetach_endpoints_at_hub labels D hubs he e).2).mpr rfl

theorem boundaryDetach_assigned_cutEdges
    (hubs : ∀ e ∈ D, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (merge : Fin k → K) (assigned : V ⊕ E → K)
    (hfixed : ∀ w i, G.boundaryBalanceLabels labels D anchor w = some i → assigned w = merge i)
    (I : Finset K) :
    (G.privatizeEnds (G.boundaryDetachSide labels D)).cutEdges (boundaryAssignedShore assigned I) =
      G.cutEdges (boundaryAssignedShore (assigned ∘ Sum.inl) I) := by
  let H := G.privatizeEnds (G.boundaryDetachSide labels D)
  let lab := G.boundaryBalanceLabels labels D anchor
  ext e
  obtain ⟨ht, hh⟩ := G.boundaryDetach_endpoint_labels labels D anchor hubs e
  have tail : assigned (H.tail e) = assigned (.inl (G.tail e)) := by
    cases hl : labels (G.tail e) with
    | none => exact congrArg assigned (G.boundaryDetach_tail_eq_inl labels D hubs e hl)
    | some i => exact (hfixed (H.tail e) i (ht.trans hl)).trans (hfixed (.inl (G.tail e)) i hl).symm
  have head : assigned (H.head e) = assigned (.inl (G.head e)) := by
    cases hl : labels (G.head e) with
    | none => exact congrArg assigned (G.boundaryDetach_head_eq_inl labels D hubs e hl)
    | some i => exact (hfixed (H.head e) i (hh.trans hl)).trans (hfixed (.inl (G.head e)) i hl).symm
  change e ∈ H.cutEdges _ ↔ _
  simp only [mem_cutEdges, boundaryAssignedShore, mem_filter, mem_univ, true_and,
    Function.comp_apply, tail, head]

omit [DecidableEq V] [DecidableEq E] in
theorem boundaryDetach_assigned_exceptional_card
    (hubs : ∀ e ∈ D, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (assigned : V ⊕ E → K) (I : Finset K) :
    (boundaryAssignedExceptional (G.boundaryBalanceLabels labels D anchor) assigned I).card =
      (boundaryAssignedExceptional labels (assigned ∘ Sum.inl) I).card := by
  have heq : boundaryAssignedExceptional (G.boundaryBalanceLabels labels D anchor) assigned I =
      (boundaryAssignedExceptional labels (assigned ∘ Sum.inl) I).map Function.Embedding.inl := by
    ext w
    cases w <;> simp [boundaryAssignedExceptional, G.boundaryBalanceLabels_none_iff labels D anchor hubs]
  rw [heq, card_map]

theorem boundaryDetach_assigned_cut_bounds
    (hubs : ∀ e ∈ D, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (merge : Fin k → K) (assigned : V ⊕ E → K)
    (hfixed : ∀ w i, G.boundaryBalanceLabels labels D anchor w = some i → assigned w = merge i)
    (I : Finset K) {q r : ℕ}
    (hcut : (∀ v, 2 * G.cutDegree (boundaryAssignedShore (assigned ∘ Sum.inl) I) v ≤
      (G.cutEdges (boundaryAssignedShore (assigned ∘ Sum.inl) I)).card + r * q) ∧
      (0 < r → 2 * q ≤ (G.cutEdges (boundaryAssignedShore (assigned ∘ Sum.inl) I)).card + r * q)) :
    let H := G.privatizeEnds (G.boundaryDetachSide labels D)
    let S := boundaryAssignedShore assigned I
    (∀ w, 2 * H.cutDegree S w ≤ (H.cutEdges S).card + r * q) ∧
      (0 < r → 2 * q ≤ (H.cutEdges S).card + r * q) := by
  let H := G.privatizeEnds (G.boundaryDetachSide labels D)
  let S := boundaryAssignedShore assigned I
  let T := boundaryAssignedShore (assigned ∘ Sum.inl) I
  have same : H.cutEdges S = G.cutEdges T := G.boundaryDetach_assigned_cutEdges labels D anchor
    hubs merge assigned hfixed I
  change (∀ w, 2 * H.cutDegree S w ≤ (H.cutEdges S).card + r * q) ∧ _
  rw [same]
  refine ⟨?_, hcut.2⟩
  intro w
  cases w with
  | inl v =>
      have deg : H.cutDegree S (.inl v) ≤ G.cutDegree T v := by
        unfold cutDegree
        rw [same]
        apply card_le_card
        intro e he
        obtain ⟨hcut, he⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hcut, ((G.boundaryDetach_inl_incides_iff labels D hubs v e).mp he).1⟩
      exact (Nat.mul_le_mul_left 2 deg).trans (hcut.1 v)
  | inr e =>
      have hdeg := (H.cutDegree_le_degree S (.inr e)).trans
        (G.privatized_private_degree_le_one (G.boundaryDetachSide labels D) e)
      by_cases he : H.cutDegree S (.inr e) = 0
      · omega
      · obtain ⟨f, hf⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
        obtain ⟨hf, _⟩ := mem_filter.mp hf
        rw [same] at hf
        have hpos : 0 < G.cutDegree T (G.tail f) := card_pos.mpr
          ⟨f, mem_filter.mpr ⟨hf, Or.inl rfl⟩⟩
        have h : 2 * G.cutDegree T (G.tail f) ≤ (G.cutEdges T).card + r * q :=
          hcut.1 (G.tail f)
        omega

end Detached

section Original

variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (F : Multigraph V E) {k q : ℕ} (O : Finset V) (labels : V → Option (Fin k))

omit [DecidableEq E] in
/-- Grouping whole labels and any exceptional vertices yields exactly one of
the original boundary shores and keeps its prescribed target. -/
theorem boundaryFin_assigned_shore
    (merge : Fin (k + 1) → K) (assigned : V ⊕ F.PrivateLeaves q O → K)
    (hfixed : ∀ w i, F.boundaryFinLabel O labels w = some i → assigned w = merge i)
    (I : Finset K) :
    ∃ (T : Finset V) (J : Finset (Option (Fin k))), T ⊆ exceptionalVertices O labels ∧
      boundaryAssignedShore assigned I = F.boundaryLabelShore q O labels T J ∧
      ((∑ i ∈ I, boundaryAssignedTarget (F.boundaryFinLabel O labels) merge assigned
        (boundaryFinTarget O labels) i : ℕ) : ZMod 2) = boundaryShoreParity O labels T J := by
  let T := (exceptionalVertices O labels).filter (fun v => assigned (.inl v) ∈ I)
  let enc := (finSuccEquiv' (Fin.last k)).symm
  let J := (boundaryAssignedOriginalLabels merge I).map enc.symm.toEmbedding
  have enc_eq (i : Option (Fin k)) : enc i = i.elim (Fin.last k) Fin.castSucc := by
    cases i <;> simp [enc]
  have hX : boundaryAssignedExceptional (F.boundaryFinLabel O labels) assigned I =
      oldLift T (F.PrivateLeaves q O) := by
    ext w
    cases w with
    | inl v =>
      simp [boundaryAssignedExceptional, F.boundaryFinLabel_none_iff, T]
    | inr w =>
      simp [boundaryAssignedExceptional, F.boundaryFinLabel_none_iff, oldLift]
  have hJ (i : Option (Fin k)) : i ∈ J ↔ merge (enc i) ∈ I := by
    simp [J, mem_map_equiv, boundaryAssignedOriginalLabels]
  refine ⟨T, J, filter_subset _ _, ?_, ?_⟩
  · ext w
    unfold boundaryAssignedShore boundaryLabelShore
    rw [mem_union, ← hX]
    simp only [boundaryAssignedExceptional, mem_filter, mem_univ, true_and]
    cases ho : F.boundaryFullLabel q O labels w with
    | none => simp [boundaryFinLabel, ho]
    | some i =>
        have hl : F.boundaryFinLabel O labels w = some (enc i) := by
          simp [boundaryFinLabel, ho, enc_eq]
        simp [hl, hJ, hfixed w _ hl]
  · rw [boundaryAssignedTarget_sum, Nat.cast_add, hX, oldLift, card_map, Nat.cast_sum,
      boundaryShoreParity]
    change _ = _ + ∑ j ∈ (boundaryAssignedOriginalLabels merge I).map enc.symm.toEmbedding,
      boundaryTargetParity O labels j
    rw [sum_map]
    congr 1
    apply sum_congr rfl
    intro i _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h : enc.symm (Fin.last k) = none := by simp [enc]
      simp only [Equiv.toEmbedding_apply, h, boundaryFinTarget, Fin.lastCases_last,
        boundaryTargetParity]
      rfl
    · have h : enc.symm j.castSucc = some j := by
        apply enc.injective
        rw [enc.apply_symm_apply, enc_eq]
        rfl
      simp only [Equiv.toEmbedding_apply, h, boundaryFinTarget, Fin.lastCases_castSucc,
        boundaryTargetParity]
      rfl

/-- The exact odd and even cut conditions on the detached boundary after
reassignments, with the natural target used by the auxiliary pairing. -/
theorem boundaryFin_detached_assigned_cut_bounds
    (hOutside : ∀ v ∉ O, labels v = none) (hd : F.maxDegree ≤ q) (hoc : F.OddCapacity q)
    (D : Finset ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))))
    (anchor : Fin (k + 1))
    (merge : Fin (k + 1) → K)
    (assigned : (V ⊕ F.PrivateLeaves q O) ⊕
      ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))) → K)
    (I : Finset K) :
    let G := F.privateLeafBoundary q O labels
    let lab := F.boundaryFinLabel (q := q) O labels
    let H := G.privatizeEnds (G.boundaryDetachSide lab D)
    let det := G.boundaryBalanceLabels lab D anchor
    let S := boundaryAssignedShore assigned I
    let weight := ∑ i ∈ I, boundaryAssignedTarget det merge assigned (boundaryFinTarget O labels) i
    (∀ e ∈ D, ∃ u i, lab u = none ∧ G.BoundaryLink lab u i e) →
    (∀ w i, det w = some i → assigned w = merge i) →
    (weight % 2 = 1 → q ≤ (H.cutEdges S).card) ∧
      (weight % 2 = 0 → ∀ w, 2 * H.cutDegree S w ≤ (H.cutEdges S).card) := by
  let G := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  let H := G.privatizeEnds (G.boundaryDetachSide lab D)
  let det := G.boundaryBalanceLabels lab D anchor
  let S := boundaryAssignedShore assigned I
  let weight := ∑ i ∈ I, boundaryAssignedTarget det merge assigned (boundaryFinTarget O labels) i
  dsimp only
  intro hubs hfixed
  have oldFixed : ∀ v i, lab v = some i → (assigned ∘ Sum.inl) v = merge i :=
    fun v i hv => hfixed (.inl v) i hv
  obtain ⟨T, J, hT, hshore, hweight⟩ := F.boundaryFin_assigned_shore O labels merge
    (assigned ∘ Sum.inl) oldFixed I
  have hcast : (weight : ZMod 2) = boundaryShoreParity O labels T J := by
    change ((∑ i ∈ I, boundaryAssignedTarget det merge assigned (boundaryFinTarget O labels) i : ℕ) :
      ZMod 2) = _
    rw [boundaryAssignedTarget_sum, G.boundaryDetach_assigned_exceptional_card lab D anchor hubs,
      ← boundaryAssignedTarget_sum lab merge (assigned ∘ Sum.inl) (boundaryFinTarget O labels) I]
    exact hweight
  obtain ⟨hodd, heven⟩ := F.full_boundary_label_cut_bounds O labels T J hT hOutside hd hoc
  change (weight % 2 = 1 → q ≤ (H.cutEdges S).card) ∧
    (weight % 2 = 0 → ∀ w, 2 * H.cutDegree S w ≤ (H.cutEdges S).card)
  refine ⟨?_, ?_⟩
  · intro ho
    rw [G.boundaryDetach_assigned_cutEdges lab D anchor hubs merge assigned hfixed I, hshore]
    exact hodd (hcast.symm.trans ((ZMod.natCast_eq_natCast_iff' _ _ 2).mpr ho))
  · intro he
    have h : (∀ v, 2 * G.cutDegree (boundaryAssignedShore (assigned ∘ Sum.inl) I) v ≤
        (G.cutEdges (boundaryAssignedShore (assigned ∘ Sum.inl) I)).card + 0 * q) ∧
        (0 < (0 : ℕ) → 2 * q ≤
          (G.cutEdges (boundaryAssignedShore (assigned ∘ Sum.inl) I)).card + 0 * q) := by
      rw [hshore, zero_mul, add_zero]
      exact ⟨heven (hcast.symm.trans ((ZMod.natCast_eq_natCast_iff' _ _ 2).mpr he)),
        fun h => (Nat.lt_irrefl 0 h).elim⟩
    simpa only [zero_mul, add_zero] using
      (G.boundaryDetach_assigned_cut_bounds lab D anchor hubs merge assigned hfixed I h).1

end Original

section BoolShore

variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype K]
  (F : Multigraph V E) {k q : ℕ} (O : Finset V) (labels : V → Option (Fin k))

/-- The exact cut data needed for the augmented-circuit inventory, on the
physical copies left after the assignment-internal edges are omitted. -/
theorem boundaryFin_detached_crossing_cut_data
    (hOutside : ∀ v ∉ O, labels v = none) (hd : F.maxDegree ≤ q) (hoc : F.OddCapacity q)
    (D : Finset ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))))
    (anchor : Fin (k + 1))
    (merge : Fin (k + 1) → K)
    (assigned : (V ⊕ F.PrivateLeaves q O) ⊕
      ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))) → K) :
    let G := F.privateLeafBoundary q O labels
    let lab := F.boundaryFinLabel (q := q) O labels
    let H := G.privatizeEnds (G.boundaryDetachSide lab D)
    let det := G.boundaryBalanceLabels lab D anchor
    let real := univ.filter (fun e => assigned (H.tail e) ≠ assigned (H.head e))
    let weight := boundaryAssignedTarget det merge assigned (boundaryFinTarget O labels)
    let target (side : K → Bool) := ∑ i ∈ univ.filter (fun i => side i = true), weight i
    let shore (side : K → Bool) := univ.filter (fun w => side (assigned w) = true)
    (∀ e ∈ D, ∃ u i, lab u = none ∧ G.BoundaryLink lab u i e) →
    (∀ w i, det w = some i → assigned w = merge i) →
    (∀ w, det w = none → H.degree w = q) →
    (∀ i, (∑ v ∈ labelledBlock lab i, G.degree v) % 2 = (q * boundaryFinTarget O labels i) % 2) →
    (∀ side, ((H.onEdges real).cutEdges (shore side)).card % 2 = (q * target side) % 2) ∧
    (∀ side, target side % 2 = 1 → q ≤ ((H.onEdges real).cutEdges (shore side)).card) ∧
    (∀ side, target side % 2 = 0 → ∀ w,
      2 * (H.onEdges real).cutDegree (shore side) w ≤ ((H.onEdges real).cutEdges (shore side)).card) := by
  let G := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  let H := G.privatizeEnds (G.boundaryDetachSide lab D)
  let det := G.boundaryBalanceLabels lab D anchor
  let real := univ.filter (fun e => assigned (H.tail e) ≠ assigned (H.head e))
  let weight := boundaryAssignedTarget det merge assigned (boundaryFinTarget O labels)
  let target (side : K → Bool) := ∑ i ∈ univ.filter (fun i => side i = true), weight i
  let shore (side : K → Bool) := univ.filter (fun w => side (assigned w) = true)
  dsimp only
  intro hubs hfixed hfull hrows
  have hrs (i : Fin (k + 1)) : (∑ v ∈ univ.filter (fun v => det v = some i), H.degree v) % 2 =
      (q * boundaryFinTarget O labels i) % 2 := by
    change (∑ v ∈ labelledBlock det i, H.degree v) % 2 = _
    have hh : (∑ v ∈ labelledBlock det i, H.degree v) = ∑ v ∈ labelledBlock lab i, G.degree v :=
      G.boundaryDetach_sum_degree lab D anchor hubs i
    rw [hh]
    exact hrows i
  have hshore (side : K → Bool) : shore side = boundaryAssignedShore assigned
      (univ.filter (fun i => side i = true)) := by
    ext w
    simp [shore, boundaryAssignedShore]
  have hc (side : K → Bool) := H.boundaryAssigned_crossing_cut_identities assigned
    (univ.filter (fun i => side i = true))
  have hb (side : K → Bool) := F.boundaryFin_detached_assigned_cut_bounds O labels hOutside hd hoc
    D anchor merge assigned (univ.filter (fun i => side i = true)) hubs hfixed
  change (∀ side, ((H.onEdges real).cutEdges (shore side)).card % 2 = (q * target side) % 2) ∧
    (∀ side, target side % 2 = 1 → q ≤ ((H.onEdges real).cutEdges (shore side)).card) ∧
    (∀ side, target side % 2 = 0 → ∀ w,
      2 * (H.onEdges real).cutDegree (shore side) w ≤ ((H.onEdges real).cutEdges (shore side)).card)
  refine ⟨?_, ?_, ?_⟩
  · intro side
    rw [hshore, (hc side).1]
    apply H.boundaryAssigned_cut_card_mod_two det merge assigned (boundaryFinTarget O labels)
      _ q hfixed hfull
    intro j
    convert hrs j using 3
    ext w
    simp
  · intro side hs
    rw [hshore, (hc side).1]
    exact (hb side).1 hs
  · intro side hs w
    rw [hshore, (hc side).1, (hc side).2]
    exact (hb side).2 hs w

end BoolShore

#audit_mathlib_axioms boundaryDetach_assigned_cutEdges
#audit_mathlib_axioms boundaryDetach_assigned_cut_bounds
#audit_mathlib_axioms boundaryFin_detached_assigned_cut_bounds
#audit_mathlib_axioms boundaryFin_detached_crossing_cut_data

end Stiebitz.Multigraph
