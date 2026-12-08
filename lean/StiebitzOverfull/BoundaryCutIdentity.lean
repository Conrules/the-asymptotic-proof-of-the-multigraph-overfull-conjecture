import StiebitzOverfull.Counting
import Mathlib.Tactic

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Multigraph V E)

/-- Move one vertex across a shore. -/
def moveAcross (S : Finset V) (v : V) : Finset V :=
  if v ∈ S then S.erase v else insert v S

omit [Fintype V] in
theorem mem_moveAcross {S : Finset V} {v w : V} :
    w ∈ moveAcross S v ↔ (w ≠ v ∧ w ∈ S) ∨ (w = v ∧ w ∉ S) := by
  by_cases he : w = v <;> by_cases hm : v ∈ S <;> simp_all [moveAcross]

omit [Fintype V] in
theorem odd_moveAcross_of_even (S : Finset V) (v : V) (he : Even S.card) :
    Odd (moveAcross S v).card := by
  obtain ⟨k, hk⟩ := he
  by_cases hv : v ∈ S
  · rw [moveAcross, if_pos hv, card_erase_of_mem hv]
    have hp := card_pos.mpr ⟨v, hv⟩
    exact ⟨k - 1, by omega⟩
  · rw [moveAcross, if_neg hv, card_insert_of_notMem hv]
    exact ⟨k, by omega⟩

/-- Number of individual cut-edge copies incident with a specified endpoint. -/
def cutDegree (S : Finset V) (v : V) : ℕ := ((G.cutEdges S).filter (G.Incides v)).card

theorem cutDegree_le_cut (S : Finset V) (v : V) : G.cutDegree S v ≤ (G.cutEdges S).card :=
  card_le_card (filter_subset _ _)

theorem cutDegree_le_degree (S : Finset V) (v : V) : G.cutDegree S v ≤ G.degree v := by
  apply card_le_card
  intro e he
  exact G.mem_incidentEdges.mpr (mem_filter.mp he).2

/-- Moving a vertex toggles exactly the cut status of its incident edges. -/
theorem cut_card_moveAcross (S : Finset V) (v : V) :
    (G.cutEdges (moveAcross S v)).card + 2 * G.cutDegree S v =
      (G.cutEdges S).card + G.degree v := by
  simp only [cutDegree, cutEdges, betweenEdges, mem_compl, degree, incidentEdges, filter_filter,
    card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [mem_moveAcross, Incides]
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v
  · exact (G.loopless e (ht.trans hh.symm)).elim
  all_goals
    by_cases hta : G.tail e ∈ S <;> by_cases hha : G.head e ∈ S <;> simp [ht, hh, hta, hha]
  all_goals split_ifs <;> decide

/-- Saturated endpoints obey the even-shore boundary inequality when the
adjacent odd shore obeys the cut lower bound. -/
theorem twice_cutDegree_le_of_saturated {q : ℕ} (S : Finset V) (v : V)
    (hdeg : G.degree v = q) (hodd : q ≤ (G.cutEdges (moveAcross S v)).card) :
    2 * G.cutDegree S v ≤ (G.cutEdges S).card := by
  have h := G.cut_card_moveAcross S v
  omega

/-- A degree-one endpoint cannot contribute more than half an even cut. -/
theorem twice_cutDegree_le_of_degree_one (S : Finset V) (v : V)
    (hv : G.degree v ≤ 1) (he : Even (G.cutEdges S).card) :
    2 * G.cutDegree S v ≤ (G.cutEdges S).card := by
  have hc := G.cutDegree_le_cut S v
  have hd := G.cutDegree_le_degree S v
  obtain ⟨m, hm⟩ := he
  omega

end Stiebitz.Multigraph
