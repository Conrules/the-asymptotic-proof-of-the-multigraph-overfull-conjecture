import StiebitzOverfull.Counting
import StiebitzOverfull.RegularizationCounting
import Mathlib.Tactic

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E)

/-- Odd-set slack, interpreted as an integer even on non-feasible graphs. -/
def slack (q : ℕ) (S : Finset V) : ℤ :=
  (q : ℤ) * (S.card : ℤ) - 2 * ((G.insideEdges S).card : ℤ)

/-- Total degree deficit on a shore. -/
def deficit (q : ℕ) (S : Finset V) : ℤ :=
  ∑ v ∈ S, ((q : ℤ) - (G.degree v : ℤ))

def TightOdd (q : ℕ) (S : Finset V) : Prop := Odd S.card ∧ G.slack q S = q

def MaximalTightOdd (q : ℕ) (S : Finset V) : Prop :=
  G.TightOdd q S ∧ ∀ ⦃T : Finset V⦄, S ⊆ T → G.TightOdd q T → S = T

omit [Fintype V] [DecidableEq E] in
theorem slack_singleton (q : ℕ) (v : V) : G.slack q {v} = q := by
  simp [slack]

omit [Fintype V] [DecidableEq E] in
theorem slack_ge_of_oddCapacity {q : ℕ} (h : G.OddCapacity q) {S : Finset V}
    (ho : Odd S.card) : (q : ℤ) ≤ G.slack q S := by
  have h₁ := h S ho
  have hp : 0 < S.card := by obtain ⟨k, hk⟩ := ho; omega
  have hmul : q * (S.card - 1) + q = q * S.card := by
    conv_rhs => rw [show S.card = (S.card - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  unfold slack
  zify at h₁ hmul
  linarith

omit [DecidableEq E] in
theorem deficit_nonneg {q : ℕ} (h : G.maxDegree ≤ q) (S : Finset V) : 0 ≤ G.deficit q S := by
  apply Finset.sum_nonneg
  intro v _
  exact sub_nonneg.mpr (by exact_mod_cast (G.degree_le_maxDegree v).trans h)

omit [DecidableEq E] in
theorem slack_eq_deficit_add_cut (q : ℕ) (S : Finset V) :
    G.slack q S = G.deficit q S + ((G.cutEdges S).card : ℤ) := by
  have hc := congrArg (fun n : ℕ => (n : ℤ)) (G.sum_degree_eq_twice_inside_add_cut S)
  push_cast at hc
  unfold slack deficit
  rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  linarith

omit [Fintype V] [DecidableEq E] in
theorem inside_add_cross_eq_inter_union (A B : Finset V) :
    (G.insideEdges A).card + (G.insideEdges B).card +
      (G.betweenEdges (A \ B) (B \ A)).card =
    (G.insideEdges (A ∩ B)).card + (G.insideEdges (A ∪ B)).card := by
  classical
  simp only [insideEdges, betweenEdges, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hta : G.tail e ∈ A <;> by_cases hha : G.head e ∈ A <;>
    by_cases htb : G.tail e ∈ B <;> by_cases hhb : G.head e ∈ B <;>
    simp [hta, hha, htb, hhb]

omit [Fintype V] [DecidableEq E] in
theorem slack_submodular_identity (q : ℕ) (A B : Finset V) :
    G.slack q A + G.slack q B = G.slack q (A ∩ B) + G.slack q (A ∪ B) +
      2 * ((G.betweenEdges (A \ B) (B \ A)).card : ℤ) := by
  have h₁ := congrArg (fun n : ℕ => (q : ℤ) * (n : ℤ)) (Finset.card_union_add_card_inter A B)
  have h₂ := congrArg (fun n : ℕ => (n : ℤ)) (G.inside_add_cross_eq_inter_union A B)
  push_cast at h₁ h₂
  unfold slack
  linarith

omit [Fintype V] in
private theorem inter_sdiff_part (A B : Finset V) :
    Disjoint (B \ A) (A ∩ B) ∧ (B \ A) ∪ (A ∩ B) = B := by
  constructor
  · apply disjoint_left.mpr
    intro v hx hi
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hi).1
  · ext v; simp; tauto

private theorem inter_compl_part (A B : Finset V) :
    Disjoint Bᶜ (A ∩ B) ∧ Bᶜ ∪ (A ∩ B) = (B \ A)ᶜ := by
  constructor
  · apply disjoint_left.mpr
    intro v hx hi
    exact (mem_compl.mp hx) (mem_inter.mp hi).2
  · ext v; simp; tauto

omit [DecidableEq E] in
theorem slack_posimodular_identity (q : ℕ) (A B : Finset V) :
    G.slack q A + G.slack q B = G.slack q (A \ B) + G.slack q (B \ A) +
      2 * G.deficit q (A ∩ B) +
      2 * ((G.betweenEdges (A ∩ B) (A ∪ B)ᶜ).card : ℤ) := by
  have hs := G.slack_submodular_identity q A Bᶜ
  have h₁ : A ∩ Bᶜ = A \ B := by ext v; simp
  have h₂ : A ∪ Bᶜ = (B \ A)ᶜ := by ext v; simp; tauto
  have h₃ : A \ Bᶜ = A ∩ B := by ext v; simp
  have h₄ : Bᶜ \ A = (A ∪ B)ᶜ := by ext v; simp; tauto
  rw [h₁, h₂, h₃, h₄] at hs
  have haddB : G.deficit q B = G.deficit q (B \ A) + G.deficit q (A ∩ B) := by
    obtain ⟨hd, hu⟩ := inter_sdiff_part A B
    conv_lhs => rw [← hu]
    simp only [deficit, sum_union hd]
  have haddC : G.deficit q (B \ A)ᶜ = G.deficit q Bᶜ + G.deficit q (A ∩ B) := by
    obtain ⟨hd, hu⟩ := inter_compl_part A B
    conv_lhs => rw [← hu]
    simp only [deficit, sum_union hd]
  have hb := G.slack_eq_deficit_add_cut q B
  have hbc := G.slack_eq_deficit_add_cut q Bᶜ
  have hd := G.slack_eq_deficit_add_cut q (B \ A)
  have hdc := G.slack_eq_deficit_add_cut q (B \ A)ᶜ
  rw [G.cutEdges_compl] at hbc hdc
  linarith

omit [Fintype V] [DecidableEq E] in
theorem tightOdd_union_of_odd_inter {q : ℕ} (hq : G.OddCapacity q) {A B : Finset V}
    (hA : G.TightOdd q A) (hB : G.TightOdd q B) (hi : Odd (A ∩ B).card) :
    G.TightOdd q (A ∪ B) := by
  have hc := Finset.card_union_add_card_inter A B
  have hu : Odd (A ∪ B).card := by
    have ha := hA.1
    have hb := hB.1
    rw [Nat.odd_iff] at ha hb hi ⊢
    omega
  refine ⟨hu, ?_⟩
  have hs := G.slack_submodular_identity q A B
  rw [hA.2, hB.2] at hs
  have hqi := G.slack_ge_of_oddCapacity hq hi
  have hqu := G.slack_ge_of_oddCapacity hq hu
  have hn : 0 ≤ ((G.betweenEdges (A \ B) (B \ A)).card : ℤ) := by positivity
  linarith

omit [DecidableEq E] in
theorem tightOdd_differences_of_even_inter {q : ℕ} (hq : G.OddCapacity q) (hd : G.maxDegree ≤ q)
    {A B : Finset V} (hA : G.TightOdd q A) (hB : G.TightOdd q B) (hi : Even (A ∩ B).card) :
    G.TightOdd q (A \ B) ∧ G.TightOdd q (B \ A) ∧ G.deficit q (A ∩ B) = 0 := by
  obtain ⟨ha, hae⟩ := inter_sdiff_part B A
  obtain ⟨hb, hbe⟩ := inter_sdiff_part A B
  have hca := card_union_of_disjoint ha
  have hcb := card_union_of_disjoint hb
  rw [hae, inter_comm B A] at hca
  rw [hbe] at hcb
  have hbad : Odd (A \ B).card ∧ Odd (B \ A).card := by
    have haOdd := hA.1
    have hbOdd := hB.1
    rw [Nat.odd_iff] at haOdd hbOdd
    obtain ⟨j, hj⟩ := hi
    constructor <;> rw [Nat.odd_iff] <;> omega
  have hs := G.slack_posimodular_identity q A B
  rw [hA.2, hB.2] at hs
  have hqa := G.slack_ge_of_oddCapacity hq hbad.1
  have hqb := G.slack_ge_of_oddCapacity hq hbad.2
  have hn := G.deficit_nonneg hd (A ∩ B)
  have he : 0 ≤ ((G.betweenEdges (A ∩ B) (A ∪ B)ᶜ).card : ℤ) := by positivity
  exact ⟨⟨hbad.1, by linarith⟩, ⟨hbad.2, by linarith⟩, by linarith⟩

omit [DecidableEq E] in
/-- Distinct maximal tight odd shores share no vertex of positive deficit. -/
theorem maximalTightOdd_degree_eq_of_inter {q : ℕ} (hq : G.OddCapacity q)
    (hd : G.maxDegree ≤ q) {A B : Finset V} (hA : G.MaximalTightOdd q A)
    (hB : G.MaximalTightOdd q B) (hne : A ≠ B) {v : V} (hv : v ∈ A ∩ B) :
    G.degree v = q := by
  have heven : Even (A ∩ B).card := by
    by_contra h
    have ho : Odd (A ∩ B).card := Nat.not_even_iff_odd.mp h
    have hU := G.tightOdd_union_of_odd_inter hq hA.1 hB.1 ho
    exact hne ((hA.2 subset_union_left hU).trans (hB.2 subset_union_right hU).symm)
  have hz := (G.tightOdd_differences_of_even_inter hq hd hA.1 hB.1 heven).2.2
  have hnon (w : V) (_hw : w ∈ A ∩ B) : 0 ≤ (q : ℤ) - (G.degree w : ℤ) := by
    exact sub_nonneg.mpr (by exact_mod_cast (G.degree_le_maxDegree w).trans hd)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hz v hv
  exact_mod_cast (sub_eq_zero.mp hzero).symm

end Stiebitz.Multigraph
