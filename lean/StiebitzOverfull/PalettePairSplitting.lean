import StiebitzOverfull.PaletteBernoulliRounding

/-! Balancing the rounded half-multiplicities before repairing the vertex degrees. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteRepair

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

/-- Each coordinate is a parallel bundle. Both rounded children conserve the bundle, deviate
    by at most a half-copy on each bundle, and have small errors on every degree row. -/
theorem exists_balanced_pair_split (a : I → ℕ) (incident : V → Finset I) (m : ℕ)
    (hm : 10^12 ≤ m) (hV : Fintype.card V ≤ 2*m) (hrow : ∀ v, (incident v).card ≤ m) :
    ∃ b c : I → ℕ,
      (∀ p, b p + c p = a p) ∧
      (∀ p, |(b p : ℝ) - (a p : ℝ)/2| ≤ 1/2 ∧ |(c p : ℝ) - (a p : ℝ)/2| ≤ 1/2) ∧
      ∀ v, let ε := (m : ℝ) ^ (2/3 : ℝ)
        |(∑ p ∈ incident v, (b p : ℝ)) - (∑ p ∈ incident v, (a p : ℝ))/2| < ε ∧
        |(∑ p ∈ incident v, (c p : ℝ)) - (∑ p ∈ incident v, (a p : ℝ))/2| < ε := by
  classical
  let z (p : I) := ((a p % 2 : ℕ) : ℝ) / 2
  have hrem (p : I) : a p % 2 ≤ 1 := by have := Nat.mod_lt (a p) (show 0 < 2 by decide); omega
  have hzr (p : I) : z p = 0 ∨ z p = 1/2 := by
    have h : a p % 2 = 0 ∨ a p % 2 = 1 := by have := hrem p; omega
    rcases h with h | h <;> simp [z,h]
  have hz (p : I) : z p ∈ Set.Icc 0 1 := by rcases hzr p with h | h <;> rw [h] <;> norm_num
  let ε := (m : ℝ) ^ (2/3 : ℝ)
  have hε : 0 < ε := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have hrow' (v : V) : (incident v ∩ PaletteFractional.fractional z).card ≤ 4*m :=
    (Finset.card_le_card Finset.inter_subset_left).trans ((hrow v).trans (by omega))
  obtain ⟨B,hBzero,_,hB⟩ := PaletteFractional.exists_binary_rounding_per_row
    z hz incident (4*m) hrow' hε (PaletteFractional.rounding_union_bound m _ hm (by omega))
  let b (p : I) := a p / 2 + (if p ∈ B then 1 else 0)
  let c (p : I) := a p - b p
  have hBodd (p : I) (hp : p ∈ B) : a p % 2 = 1 := by
    have h : a p % 2 ≠ 0 := fun h0 => hBzero p (by simp [z,h0]) hp
    have := hrem p
    omega
  have hb (p : I) : b p ≤ a p := by
    have h := Nat.mod_add_div (a p) 2
    by_cases hp : p ∈ B
    · have hh := hBodd p hp
      simp only [b,hp,if_true]
      omega
    · simp only [b,hp,if_false,add_zero]
      omega
  have hcons (p : I) : b p + c p = a p := Nat.add_sub_of_le (hb p)
  have hconsR (p : I) : (b p : ℝ) + (c p : ℝ) = (a p : ℝ) := by exact_mod_cast hcons p
  have hdiff (p : I) : (b p : ℝ) - (a p : ℝ)/2 =
      (if p ∈ B then (1 : ℝ) else 0) - z p := by
    have hn : a p = 2 * (a p / 2) + a p % 2 := by
      have := Nat.mod_add_div (a p) 2
      omega
    have hr : (a p : ℝ) = 2 * ((a p / 2 : ℕ) : ℝ) + ((a p % 2 : ℕ) : ℝ) := by exact_mod_cast hn
    simp only [b, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, z]
    linarith
  refine ⟨b,c,hcons,fun p => ?_,fun v => ?_⟩
  · have h₁ : |(b p : ℝ) - (a p : ℝ)/2| ≤ 1/2 := by
      rw [hdiff]
      by_cases hp : p ∈ B
      · have h := hBodd p hp
        norm_num [hp,z,h]
      · rcases hzr p with h | h <;> norm_num [hp,h]
    refine ⟨h₁,?_⟩
    rw [show (c p : ℝ) - (a p : ℝ)/2 = -((b p : ℝ) - (a p : ℝ)/2) by linarith [hconsR p],abs_neg]
    exact h₁
  · have hsum : (∑ p ∈ incident v, (b p : ℝ)) - (∑ p ∈ incident v, (a p : ℝ))/2 =
        ((incident v ∩ B).card : ℝ) - ∑ p ∈ incident v, z p := by
      simp_rw [Finset.sum_div, ← Finset.sum_sub_distrib, hdiff, Finset.sum_sub_distrib]
      congr 1
      have hs : (incident v).filter (· ∈ B) = incident v ∩ B := by ext i; simp
      rw [← hs, Finset.card_filter, Nat.cast_sum]
      simp
    refine ⟨?_,?_⟩
    · rw [hsum]; exact hB v
    · have hsumR : (∑ p ∈ incident v, (b p : ℝ)) + (∑ p ∈ incident v, (c p : ℝ)) =
          ∑ p ∈ incident v, (a p : ℝ) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hconsR]
      rw [show (∑ p ∈ incident v, (c p : ℝ)) - (∑ p ∈ incident v, (a p : ℝ))/2 =
          -((∑ p ∈ incident v, (b p : ℝ)) - (∑ p ∈ incident v, (a p : ℝ))/2) by
           linarith,abs_neg,hsum]
      exact hB v

end Stiebitz.PaletteRepair

