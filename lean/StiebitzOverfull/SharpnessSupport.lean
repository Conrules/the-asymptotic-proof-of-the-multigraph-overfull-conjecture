import StiebitzOverfull.SharpnessPositions
import StiebitzOverfull.Counting

/-! A combinatorial proof of the support calculation, using only short finite checks. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Petersen

private def incidenceTable (v : Vertex) : Finset Position :=
  ![{0, 4, 10}, {0, 1, 11}, {1, 2, 12}, {2, 3, 13}, {3, 4, 14},
    {5, 8, 10}, {6, 9, 11}, {5, 7, 12}, {6, 8, 13}, {7, 9, 14}] v

private theorem incidenceTable_eq : ∀ v : Vertex, univ.filter (Incides v) = incidenceTable v := by
  decide

private def cyclePositions : Finset Position := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}

private theorem cyclePositions_eq : univ.filter Cycle = cyclePositions := by decide

private def bit (M : Finset Position) (p : Position) : ℕ := if p ∈ M then 1 else 0

private theorem bit_le_one (M : Finset Position) (p : Position) : bit M p ≤ 1 := by
  by_cases hp : p ∈ M <;> simp [bit, hp]

private theorem filter_card_of_listed {P : Position → Prop} [DecidablePred P]
    (M L : Finset Position) (hL : univ.filter P = L) :
    (M.filter P).card = ∑ p ∈ L, bit M p := by
  have h : M.filter P = L.filter (· ∈ M) := by
    rw [← hL]
    ext p
    simp [and_comm]
  rw [h, Finset.card_filter]
  rfl

set_option maxHeartbeats 0 in
/-- A perfect matching in the Petersen support uses either four or zero cycle positions. -/
theorem cycle_count_of_perfect (M : Finset Position)
    (h : ∀ v : Vertex, (M.filter (Incides v)).card = 1) :
    (M.filter Cycle).card = 0 ∨ (M.filter Cycle).card = 4 := by
  have hsum (v : Vertex) : ∑ p ∈ incidenceTable v, bit M p = 1 :=
    (filter_card_of_listed M _ (incidenceTable_eq v)).symm.trans (h v)
  have h0 : bit M 0 + bit M 4 + bit M 10 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 0
  have h1 : bit M 0 + bit M 1 + bit M 11 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 1
  have h2 : bit M 1 + bit M 2 + bit M 12 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 2
  have h3 : bit M 2 + bit M 3 + bit M 13 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 3
  have h4 : bit M 3 + bit M 4 + bit M 14 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 4
  have h5 : bit M 5 + bit M 8 + bit M 10 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 5
  have h6 : bit M 6 + bit M 9 + bit M 11 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 6
  have h7 : bit M 5 + bit M 7 + bit M 12 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 7
  have h8 : bit M 6 + bit M 8 + bit M 13 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 8
  have h9 : bit M 7 + bit M 9 + bit M 14 = 1 := by
    simpa (config := { decide := true }) [incidenceTable, Finset.sum_insert, Nat.add_assoc]
      using hsum 9
  have hcycle : (M.filter Cycle).card =
      bit M 0 + bit M 1 + bit M 2 + bit M 3 + bit M 4 +
      bit M 5 + bit M 6 + bit M 7 + bit M 8 + bit M 9 := by
    rw [filter_card_of_listed M _ cyclePositions_eq]
    simp (config := { decide := true }) [cyclePositions, Finset.sum_insert, Nat.add_assoc]
  rw [hcycle]
  have b0 := bit_le_one M 0
  have b1 := bit_le_one M 1
  have b2 := bit_le_one M 2
  have b3 := bit_le_one M 3
  have b4 := bit_le_one M 4
  have b5 := bit_le_one M 5
  have b6 := bit_le_one M 6
  have b7 := bit_le_one M 7
  have b8 := bit_le_one M 8
  have b9 := bit_le_one M 9
  have b10 := bit_le_one M 10
  have b11 := bit_le_one M 11
  have b12 := bit_le_one M 12
  have b13 := bit_le_one M 13
  have b14 := bit_le_one M 14
  by_cases s0 : bit M 10 = 0 <;> by_cases s1 : bit M 11 = 0 <;>
    by_cases s2 : bit M 12 = 0 <;> by_cases s3 : bit M 13 = 0 <;>
    by_cases s4 : bit M 14 = 0 <;> omega

private def core : Multigraph Vertex Position := ⟨tail, head, loopless⟩

/-- The all-spoke matching followed by the five single-spoke matchings. -/
def matching (i : Fin 6) : Finset Position :=
  ![{10, 11, 12, 13, 14}, {1, 3, 6, 7, 10}, {2, 4, 7, 8, 11},
    {0, 3, 8, 9, 12}, {1, 4, 5, 9, 13}, {0, 2, 5, 6, 14}] i

theorem matching_perfect : ∀ (i : Fin 6) (v : Vertex),
    ((matching i).filter (Incides v)).card = 1 := by decide

private theorem matching_disjoint (i : Fin 6) : core.EdgeMatching (matching i) := by
  intro e f he hf hnef hadj
  obtain ⟨v, hev, hfv⟩ := hadj
  have he' : e ∈ (matching i).filter (Incides v) := Finset.mem_filter.mpr ⟨he, hev⟩
  have hf' : f ∈ (matching i).filter (Incides v) := Finset.mem_filter.mpr ⟨hf, hfv⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (matching_perfect i v)
  rw [hz, Finset.mem_singleton] at he' hf'
  exact hnef (he'.trans hf'.symm)

private theorem matching_twice : ∀ p : Position,
    (univ.filter (fun i : Fin 6 => p ∈ matching i)).card = 2 := by decide

theorem matching_spokes : ∀ p : Position, p ∈ matching 0 ↔ ¬ Cycle p := by decide

theorem shape_odd_capacity (S : Finset Vertex) (hS : S.card % 2 = 1) :
    2 * (univ.filter (Contained S)).card ≤ 3 * (S.card - 1) ∧
    2 * (univ.filter (fun p => Contained S p ∧ ¬ Cycle p)).card ≤ S.card - 1 := by
  have hlimit (i : Fin 6) : 2 * ((matching i).filter (Contained S)).card ≤ S.card - 1 := by
    have hm : core.EdgeMatching ((matching i).filter (Contained S)) := by
      intro e f he hf
      exact matching_disjoint i (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1
    have hi : (matching i).filter (Contained S) ⊆ core.insideEdges S := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have := hm.two_card_le_of_inside core hi
    omega
  have htally : (∑ i : Fin 6, ((matching i).filter (Contained S)).card) =
      2 * (univ.filter (Contained S)).card := by
    have h (i : Fin 6) : ((matching i).filter (Contained S)).card =
        ∑ p ∈ univ.filter (Contained S), if p ∈ matching i then 1 else 0 := by
      have h' : (matching i).filter (Contained S) =
          (univ.filter (Contained S)).filter (· ∈ matching i) := by
        ext p
        simp [and_comm]
      rw [h', Finset.card_filter]
    simp_rw [h]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, matching_twice]
    simp [Nat.mul_comm]
  constructor
  · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlimit i)
    rw [← Finset.mul_sum, htally] at hsum
    simp at hsum
    omega
  · have h0 := hlimit 0
    have he : (matching 0).filter (Contained S) =
        univ.filter (fun p => Contained S p ∧ ¬ Cycle p) := by
      ext p
      simp [matching_spokes, and_comm]
    rwa [he] at h0

end Stiebitz.Petersen

