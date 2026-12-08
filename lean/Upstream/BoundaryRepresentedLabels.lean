import Upstream.BoundarySelectedPairs
import StiebitzOverfull.BoundaryFinInterface

/-! Every label occupied after the moves has an original labelled vertex.
The strongest positive connection supplies the initial witness and each
recorded move only uses the old assignment of an actual neighbour. -/

open Finset
open scoped Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E)

omit [DecidableEq E] in
theorem boundary_selected_labels_represented {k q μ : ℕ}
    (kpos : 1 ≤ k) (qpos : 0 < q) (labels : V → Option (Fin k))
    (main : V → Fin k)
    (weight : ∀ u, labels u = none →
      1 / (2 * (k : ℝ)) ≤ G.boundaryLinkWeight labels q u (main u))
    (colour : E → Fin q) (marked leaf : Finset (Fin q)) (target : Fin k → ℕ)
    (D : G.BoundarySelectedPairs labels
      (G.boundaryComponent labels boundaryEdgeFraction q)
      (G.boundaryAssignment labels boundaryEdgeFraction q main)
      (G.boundaryHeavyVertices labels boundaryEdgeFraction q main) colour marked leaf target μ) :
    ∀ u, ∃ (i : Fin k) (v : V), labels v = some i ∧
      boundaryReassign (G.boundaryAssignment labels boundaryEdgeFraction q main) D.requirements u =
        G.boundaryComponent labels boundaryEdgeFraction q i := by
  let assigned := G.boundaryAssignment labels boundaryEdgeFraction q main
  let merge := G.boundaryComponent labels boundaryEdgeFraction q
  have initial (u : V) : ∃ (i : Fin k) (v : V), labels v = some i ∧ assigned u = merge i := by
    cases hu : labels u with
    | some i => exact ⟨i, u, hu, G.boundaryAssignment_of_label labels boundaryEdgeFraction q main hu⟩
    | none =>
      have pos : 0 < G.boundaryLinkWeight labels q u (main u) := by
        have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        exact (one_div_pos.mpr (mul_pos (by norm_num) hk)).trans_le (weight u hu)
      have hcopy : (G.boundaryLinkCopies labels u (main u)).Nonempty := by
        rw [← card_pos]
        by_contra! h
        have zero : (G.boundaryLinkCopies labels u (main u)).card = 0 := by omega
        simp [boundaryLinkWeight, zero] at pos
      obtain ⟨e, he⟩ := hcopy
      obtain ⟨v, hv, _⟩ := (G.mem_boundaryLinkCopies labels).mp he
      exact ⟨main u, v, hv, G.boundaryAssignment_of_exceptional labels boundaryEdgeFraction q main hu⟩
  have poolNonempty : D.pool.Nonempty := by
    rw [← card_pos]
    have pos : 0 < (D.pool.card : ℚ) := by
      have hq : (0 : ℚ) < q := by exact_mod_cast qpos
      exact (mul_pos (mul_pos (by norm_num) boundaryReserveFraction_pos) hq).trans_le D.pool_large
    exact_mod_cast pos
  obtain ⟨colourChosen, hchosen⟩ := poolNonempty
  intro u
  by_cases hu : u ∈ D.requirements.image Prod.fst
  · let moved := boundaryReassign assigned D.requirements u
    have req : (u, moved) ∈ D.requirements := boundaryReassign_mem assigned D.requirements hu
    have hrecord := (D.pool_records colourChosen hchosen).1 req
    unfold boundaryGraphRecord at hrecord
    obtain ⟨w, _, hentry⟩ := mem_biUnion.mp hrecord
    obtain ⟨e, _, hp⟩ := mem_image.mp hentry
    obtain ⟨i, v, hv, hmerge⟩ := initial (G.boundaryOppositeEndpoint w e)
    exact ⟨i, v, hv, (congrArg Prod.snd hp).symm.trans hmerge⟩
  · rw [boundaryReassign_notMem assigned D.requirements hu]
    exact initial u

#audit_mathlib_axioms boundary_selected_labels_represented

omit [Fintype V] [DecidableEq E] in
private theorem boundaryFinLabel_original {k q : ℕ} (O : Finset V) (labels : V → Option (Fin k))
    {v : V ⊕ G.PrivateLeaves q O} {i : Fin (k + 1)}
    (hv : G.boundaryFinLabel (q := q) O labels v = some i) :
    i = Fin.last k ∨ ∃ j w, labels w = some j ∧ i = Fin.castSucc j := by
  cases v with
  | inr leaf =>
    have hi : Fin.last k = i := by simpa [boundaryFinLabel, boundaryFullLabel] using hv
    exact Or.inl hi.symm
  | inl u =>
    by_cases hO : u ∈ O
    · cases hj : labels u with
      | none => simp [boundaryFinLabel, boundaryFullLabel, hO, hj] at hv
      | some j =>
        have hi : Fin.castSucc j = i := by simpa [boundaryFinLabel, boundaryFullLabel, hO, hj] using hv
        exact Or.inr ⟨j, u, hj, hi.symm⟩
    · have hi : Fin.last k = i := by simpa [boundaryFinLabel, boundaryFullLabel, hO] using hv
      exact Or.inl hi.symm

omit [DecidableEq E] in
/-- Occupied detached labels are the exterior label or a class containing
an original vertex from an active block of the manuscript. -/
theorem boundaryFin_detached_labels_represented {K : Type} {k q : ℕ}
    (O : Finset V) (labels : V → Option (Fin k)) :
    let J := G.privateLeafBoundary q O labels
    let lab := G.boundaryFinLabel (q := q) O labels
    let copies := (G.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))
    ∀ D : Finset ↥copies, let det := J.boundaryBalanceLabels lab D (Fin.last k)
    ∀ (merge : Fin (k + 1) → K) (assigned : ((V ⊕ G.PrivateLeaves q O) ⊕ ↥copies) → K),
      (∀ w, ∃ i v, det v = some i ∧ assigned w = merge i) →
      ∀ w, assigned w = merge (Fin.last k) ∨
        ∃ i v, labels v = some i ∧ assigned w = merge (Fin.castSucc i) := by
  let J := G.privateLeafBoundary q O labels
  let lab := G.boundaryFinLabel (q := q) O labels
  dsimp only
  intro D merge assigned h w
  obtain ⟨i, v, hv, hassigned⟩ := h w
  have classify : i = Fin.last k ∨ ∃ j u, labels u = some j ∧ i = Fin.castSucc j := by
    cases v with
    | inl u => exact G.boundaryFinLabel_original O labels hv
    | inr e =>
      by_cases he : e ∈ D
      · simp only [boundaryBalanceLabels, if_pos he, privatizedLabels] at hv
        change (J.boundaryDetachSide lab D e).elim none
          (fun head => if head then lab (J.head e) else lab (J.tail e)) = some i at hv
        cases hs : J.boundaryDetachSide lab D e with
        | none => simp [hs] at hv
        | some b =>
          cases b
          · have ht : lab (J.tail e) = some i := by simpa [hs] using hv
            exact G.boundaryFinLabel_original O labels ht
          · have ht : lab (J.head e) = some i := by simpa [hs] using hv
            exact G.boundaryFinLabel_original O labels ht
      · exact Or.inl (by simpa [boundaryBalanceLabels, he, eq_comm] using hv)
  rcases classify with hlast | ⟨j, u, hu, hi⟩
  · exact Or.inl (hassigned.trans (congrArg merge hlast))
  · exact Or.inr ⟨j, u, hu, hassigned.trans (congrArg merge hi)⟩

#audit_mathlib_axioms boundaryFin_detached_labels_represented

end Stiebitz.Multigraph
