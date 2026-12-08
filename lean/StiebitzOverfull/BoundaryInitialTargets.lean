import StiebitzOverfull.BoundaryInitialParity
import StiebitzOverfull.BoundaryAllCuts

/-! Exact target parities for the original block labels and the extra leaf/ambient label. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)
variable {q k : ℕ} (O : Finset V) (labels : V → Option (Fin k))

/-- The labels on the actual boundary, with the leaf/ambient label last. -/
def boundaryFinLabel : V ⊕ G.PrivateLeaves q O → Option (Fin (k + 1)) :=
  fun v => (G.boundaryFullLabel q O labels v).map (fun i => i.elim (Fin.last k) Fin.castSucc)

/-- The extra label requires parity equal to that of the entire exterior. -/
def boundaryFinTarget (i : Fin (k + 1)) : ℕ :=
  Fin.lastCases O.card (fun j => (O.filter (fun v => labels v = some j)).card) i

theorem labelledBlock_boundaryFin_castSucc (i : Fin k) :
    labelledBlock (G.boundaryFinLabel (q := q) O labels) i.castSucc =
      oldLift (O.filter (fun v => labels v = some i)) (G.PrivateLeaves q O) := by
  ext v
  cases v with
  | inl u =>
    rw [mem_oldLift_inl]
    by_cases hu : u ∈ O
    · cases hl : labels u <;> simp [labelledBlock, boundaryFinLabel, boundaryFullLabel, hu, hl]
    · simp [labelledBlock, boundaryFinLabel, boundaryFullLabel, hu, (Fin.castSucc_lt_last i).ne.symm]
  | inr u =>
    simp [labelledBlock, boundaryFinLabel, boundaryFullLabel, oldLift,
      (Fin.castSucc_lt_last i).ne.symm]

theorem labelledBlock_boundaryFin_last :
    labelledBlock (G.boundaryFinLabel (q := q) O labels) (Fin.last k) =
      (oldLift O (G.PrivateLeaves q O))ᶜ := by
  ext v
  cases v with
  | inl u =>
    rw [mem_compl, mem_oldLift_inl]
    by_cases hu : u ∈ O
    · cases hl : labels u with
      | none => simp [labelledBlock, boundaryFinLabel, boundaryFullLabel, hu, hl]
      | some j =>
        simp [labelledBlock, boundaryFinLabel, boundaryFullLabel, hu, hl, (Fin.castSucc_lt_last j).ne]
    · simp [labelledBlock, boundaryFinLabel, boundaryFullLabel, hu]
  | inr u => simp [labelledBlock, boundaryFinLabel, boundaryFullLabel, oldLift]

/-- Before restricting to the boundary, colours which saturate the old
exterior already satisfy the target parity at every label. -/
theorem ColouringOn.boundaryFin_initial_targets
    {S : Finset (G.PrivateLeafCopies q O)} (C : (G.withPrivateLeaves q O).ColouringOn S q)
    (a : Fin q) (hsat : ∀ v ∈ O, a ∈ C.coloursAt (.inl v)) (i : Fin (k + 1)) :
    C.coveredCount a (labelledBlock (G.boundaryFinLabel (q := q) O labels) i) % 2 =
      (boundaryFinTarget O labels i) % 2 := by
  have hsat' (T : Finset V) (hT : T ⊆ O) :
      C.coveredCount a (oldLift T (G.PrivateLeaves q O)) = T.card := by
    unfold ColouringOn.coveredCount
    rw [filter_eq_self.mpr, oldLift, card_map]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
    exact hsat u (hT hu)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [G.labelledBlock_boundaryFin_last, boundaryFinTarget, Fin.lastCases_last]
    have h := C.coveredCount_add_compl a (oldLift O (G.PrivateLeaves q O))
    rw [hsat' O (subset_refl _), C.coveredCount_univ] at h
    omega
  · rw [G.labelledBlock_boundaryFin_castSucc, boundaryFinTarget, Fin.lastCases_castSucc]
    rw [hsat' _ (filter_subset _ _)]


set_option maxHeartbeats 750000 in
/-- The row degree parity required to split the combined labels after
repairing the boundary is the parity of the prescribed target times q. -/
theorem boundaryFin_degree_row_parity (hd : G.maxDegree ≤ q) (i : Fin (k + 1)) :
    let K := G.withPrivateLeaves q O
    let lab := G.boundaryFinLabel (q := q) O labels
    let J := K.boundaryGraph lab
    (∑ v ∈ labelledBlock lab i, J.degree v) % 2 =
      (q * boundaryFinTarget O labels i) % 2 := by
  let K := G.withPrivateLeaves q O
  let lab := G.boundaryFinLabel (q := q) O labels
  let J := K.boundaryGraph lab
  let S := labelledBlock lab i
  have hcut : (J.cutEdges S).card = (K.cutEdges S).card := by
    apply (K.boundaryGraph_cut_identities lab S (fun u v j hu hv => ?_)).1
    simp only [S, labelledBlock, mem_filter, mem_univ, true_and, hu, hv]
  have hl (T : Finset V) (ht : T ⊆ O) :
      (∑ v ∈ oldLift T (G.PrivateLeaves q O), K.degree v) = q * T.card := by
    unfold oldLift
    rw [sum_map]
    change (∑ v ∈ T, K.degree (Sum.inl v)) = q * T.card
    rw [sum_congr rfl (fun u hu => show K.degree (Sum.inl u) = q from
      G.withPrivateLeaves_degree_old O hd (ht hu))]
    simp [Nat.mul_comm]
  have hrow : (J.cutEdges S).card % 2 = (q * boundaryFinTarget O labels i) % 2 := by
    rw [hcut]
    have row (j : Fin (k + 1)) :
        (K.cutEdges (labelledBlock lab j)).card % 2 = (q * boundaryFinTarget O labels j) % 2 := by
      refine Fin.lastCases ?_ (fun j => ?_) j
      · dsimp only [lab]
        rw [G.labelledBlock_boundaryFin_last, K.cutEdges_compl, boundaryFinTarget, Fin.lastCases_last]
        have hv := K.sum_degree_eq_twice_inside_add_cut (oldLift O (G.PrivateLeaves q O))
        rw [hl O (subset_refl _)] at hv
        omega
      · dsimp only [lab]
        rw [G.labelledBlock_boundaryFin_castSucc, boundaryFinTarget, Fin.lastCases_castSucc]
        have hv := K.sum_degree_eq_twice_inside_add_cut
          (oldLift (O.filter (fun v => labels v = some j)) (G.PrivateLeaves q O))
        rw [hl _ (filter_subset _ _)] at hv
        omega
    exact row i
  change (∑ v ∈ S, J.degree v) % 2 = _
  rw [J.sum_degree_eq_twice_inside_add_cut S]
  omega

end Stiebitz.Multigraph
