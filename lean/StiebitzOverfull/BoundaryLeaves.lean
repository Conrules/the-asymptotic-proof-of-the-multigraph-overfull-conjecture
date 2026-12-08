import StiebitzOverfull.BoundaryCutIdentity
import StiebitzOverfull.CompletionAssembly
import StiebitzOverfull.RegularizationTight

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} (G : Multigraph V E)

private def noEdges (W : Type) : Multigraph W Empty where
  tail := Empty.elim
  head := Empty.elim
  loopless e := nomatch e

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- Every old vertex in `O` has its own `q - d(v)` distinguishable leaves. -/
abbrev PrivateLeaves (q : ℕ) (O : Finset V) :=
  Σ v : V, Fin (if v ∈ O then q - G.degree v else 0)

def privateLeafSlot (q : ℕ) (O : Finset V) (v : V) (w : G.PrivateLeaves q O) : ℕ :=
  if w.1 = v then 1 else 0

/-- Add private leaves at the chosen original vertices. -/
def withPrivateLeaves (q : ℕ) (O : Finset V) :
    Multigraph (V ⊕ G.PrivateLeaves q O) (CompletionEdge E Empty (G.privateLeafSlot q O)) :=
  G.joinWithSlots (noEdges (G.PrivateLeaves q O)) (G.privateLeafSlot q O)

theorem withPrivateLeaves_degree_old {q : ℕ} (O : Finset V) (hd : G.maxDegree ≤ q)
    {v : V} (hv : v ∈ O) : (G.withPrivateLeaves q O).degree (.inl v) = q := by
  rw [withPrivateLeaves, G.joinWithSlots_degree_old]
  have hs : (∑ w : G.PrivateLeaves q O, G.privateLeafSlot q O v w) = q - G.degree v := by
    rw [Fintype.sum_sigma]
    simp_rw [privateLeafSlot]
    have hs' : (∑ a : V, ∑ _i : Fin (if a ∈ O then q - G.degree a else 0),
        if a = v then 1 else 0) = ∑ a : V, if a = v then (if a ∈ O then q - G.degree a else 0) else 0 := by
      apply sum_congr rfl
      intro a _
      by_cases h : a = v <;> simp [h]
    rw [hs']
    simp [hv]
  rw [hs]
  exact Nat.add_sub_of_le ((G.degree_le_maxDegree v).trans hd)

theorem withPrivateLeaves_degree_leaf (q : ℕ) (O : Finset V) (w : G.PrivateLeaves q O) :
    (G.withPrivateLeaves q O).degree (.inr w) = 1 := by
  rw [withPrivateLeaves, G.joinWithSlots_degree_fresh]
  have he : (noEdges (G.PrivateLeaves q O)).degree w = 0 := by simp [degree, incidentEdges]
  rw [he]
  simp [privateLeafSlot, eq_comm]

theorem withPrivateLeaves_cut_eq_slack {q : ℕ} (O : Finset V) (hd : G.maxDegree ≤ q)
    (U : Finset V) (hU : U ⊆ O) :
    (((G.withPrivateLeaves q O).cutEdges (oldLift U (G.PrivateLeaves q O))).card : ℤ) = G.slack q U := by
  let W := G.PrivateLeaves q O
  let R := G.withPrivateLeaves q O
  have hc := R.sum_degree_eq_twice_inside_add_cut (oldLift U W)
  have hins : (R.insideEdges (oldLift U W)).card = (G.insideEdges U).card :=
    G.joinWithSlots_insideOld_card (noEdges W) (G.privateLeafSlot q O) U
  rw [hins] at hc
  have hdSum : (∑ v ∈ oldLift U W, R.degree v) = q * U.card := by
    unfold oldLift
    rw [sum_map]
    calc
      _ = ∑ _v ∈ U, q := sum_congr rfl fun v hv => G.withPrivateLeaves_degree_old O hd (hU hv)
      _ = _ := by simp [Nat.mul_comm]
  rw [hdSum] at hc
  change ((R.cutEdges (oldLift U W)).card : ℤ) = G.slack q U
  unfold slack
  zify at hc
  omega

omit [Fintype V] [Fintype E] in
private theorem oldLift_moveAcross {W : Type} [DecidableEq W] (U : Finset V) (v : V) :
    oldLift (moveAcross U v) W = moveAcross (oldLift U W) (.inl v) := by
  ext a
  cases a with
  | inl w => simp [oldLift, mem_moveAcross]
  | inr w => simp [oldLift, mem_moveAcross]

omit [Fintype V] [Fintype E] in
private theorem moveAcross_subset {S O : Finset V} {v : V} (hS : S ⊆ O) (hv : v ∈ O) :
    moveAcross S v ⊆ O := by
  intro w hw
  rcases mem_moveAcross.mp hw with ⟨_, he⟩ | ⟨rfl, _⟩
  · exact hS he
  · exact hv

theorem withPrivateLeaves_odd_cut_bound {q : ℕ} (O : Finset V) (hd : G.maxDegree ≤ q)
    (hoc : G.OddCapacity q) {U : Finset V} (hU : U ⊆ O) (ho : Odd U.card) :
    q ≤ ((G.withPrivateLeaves q O).cutEdges (oldLift U (G.PrivateLeaves q O))).card := by
  have hh := G.withPrivateLeaves_cut_eq_slack O hd U hU
  have hq := G.slack_ge_of_oddCapacity hoc ho
  exact_mod_cast (show (q : ℤ) ≤ _ from hh ▸ hq)

theorem withPrivateLeaves_even_cut {q : ℕ} (O : Finset V) (hd : G.maxDegree ≤ q)
    {U : Finset V} (hU : U ⊆ O) (he : Even U.card) :
    Even ((G.withPrivateLeaves q O).cutEdges (oldLift U (G.PrivateLeaves q O))).card := by
  let R := G.withPrivateLeaves q O
  have hh := G.withPrivateLeaves_cut_eq_slack O hd U hU
  unfold slack at hh
  obtain ⟨k, hk⟩ := he
  have hcard : (U.card : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (show U.card = 2 * k by omega)
  rw [hcard] at hh
  have heq : (q : ℤ) * (2 * (k : ℤ)) - 2 * ((G.insideEdges U).card : ℤ) =
      2 * ((q : ℤ) * (k : ℤ) - ((G.insideEdges U).card : ℤ)) := by ring
  rw [heq] at hh
  rw [Nat.even_iff]
  omega

variable [DecidableEq E]

omit [Fintype V] in
/-- The even-shore inequality for an unsaturated vertex outside the shore
follows by considering the old odd shore enlarged by that vertex. -/
theorem twice_between_singleton_le_slack {q : ℕ} (hoc : G.OddCapacity q)
    {U : Finset V} (he : Even U.card) {v : V} (hv : v ∉ U) :
    2 * ((G.betweenEdges U {v}).card : ℤ) ≤ G.slack q U := by
  have ho := odd_moveAcross_of_even U v he
  rw [moveAcross, if_neg hv] at ho
  have hdis : Disjoint U {v} := by simpa using hv
  have hins := G.insideEdges_union_card_of_disjoint hdis
  have hU : U ∪ {v} = insert v U := by rw [union_comm, singleton_union]
  rw [hU, G.insideEdges_singleton, card_empty, add_zero] at hins
  have hc := hoc (insert v U) ho
  rw [hins, card_insert_of_notMem hv, Nat.add_sub_cancel] at hc
  unfold slack
  zify at hc
  linarith

omit [DecidableEq E] in
private theorem cutDegree_eq_between_singleton_of_not_mem {U : Finset V} {v : V} (hv : v ∉ U) :
    G.cutDegree U v = (G.betweenEdges U {v}).card := by
  unfold cutDegree
  congr 1
  ext e
  simp only [mem_filter, mem_cutEdges, mem_betweenEdges, mem_singleton, Incides]
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;> simp [ht, hh, hv]

omit [DecidableEq E] in
private theorem withPrivateLeaves_between_old_old_card (q : ℕ) (O U : Finset V) (v : V) :
    ((G.withPrivateLeaves q O).betweenEdges (oldLift U (G.PrivateLeaves q O)) {Sum.inl v}).card =
      (G.betweenEdges U {v}).card := by
  rw [(G.withPrivateLeaves q O).betweenEdges_comm, G.betweenEdges_comm U,
    (G.withPrivateLeaves q O).betweenEdges_singleton_card, G.betweenEdges_singleton_card]
  unfold oldLift
  rw [sum_map]
  exact sum_congr rfl fun w _ => G.joinWithSlots_multiplicity_old (noEdges (G.PrivateLeaves q O))
    (G.privateLeafSlot q O) v w

/-- All endpoints of an even original shore satisfy the boundary cut
inequality. Attach leaves to every old vertex for the ordinary boundary
lemma, or only to vertices outside the distinguished seed in the ambient
version. -/
theorem withPrivateLeaves_twice_cutDegree_le {q : ℕ} (O : Finset V) (hd : G.maxDegree ≤ q)
    (hoc : G.OddCapacity q) {U : Finset V} (hU : U ⊆ O) (he : Even U.card)
    (w : V ⊕ G.PrivateLeaves q O) :
    2 * (G.withPrivateLeaves q O).cutDegree (oldLift U (G.PrivateLeaves q O)) w ≤
      ((G.withPrivateLeaves q O).cutEdges (oldLift U (G.PrivateLeaves q O))).card := by
  let W := G.PrivateLeaves q O
  let R := G.withPrivateLeaves q O
  cases w with
  | inl v =>
    by_cases hv : v ∈ O
    · apply R.twice_cutDegree_le_of_saturated _ _ (G.withPrivateLeaves_degree_old O hd hv)
      rw [← oldLift_moveAcross]
      exact G.withPrivateLeaves_odd_cut_bound O hd hoc (moveAcross_subset hU hv)
        (odd_moveAcross_of_even U v he)
    · have hn : v ∉ U := fun h => hv (hU h)
      have hn' : Sum.inl v ∉ oldLift U W := by simpa [oldLift] using hn
      rw [R.cutDegree_eq_between_singleton_of_not_mem hn', G.withPrivateLeaves_between_old_old_card]
      exact_mod_cast (show 2 * ((G.betweenEdges U {v}).card : ℤ) ≤ _ from
        (G.twice_between_singleton_le_slack hoc he hn).trans_eq (G.withPrivateLeaves_cut_eq_slack O hd U hU).symm)
  | inr w =>
    exact R.twice_cutDegree_le_of_degree_one _ _ (G.withPrivateLeaves_degree_leaf q O w).le
      (G.withPrivateLeaves_even_cut O hd hU he)

end Stiebitz.Multigraph
