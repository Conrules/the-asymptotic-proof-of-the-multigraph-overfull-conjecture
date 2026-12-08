import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The multiplicity and omission errors do not depend on the depth of splitting. -/

namespace Stiebitz

/-- One pairing receives at most half a unit of rounding error and one unit of
    repair error per split. Their halving recurrence stays within three units. -/
theorem bounded_multiplicity_error (a : ℕ → ℝ)
    (step : ∀ j, |a (j + 1) - a j / 2| ≤ 3 / 2) :
    ∀ j, |a j - a 0 / (2 : ℝ) ^ j| ≤ 3 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      have he : a (j + 1) - a 0 / (2 : ℝ) ^ (j + 1) =
          (a (j + 1) - a j / 2) + (a j - a 0 / (2 : ℝ) ^ j) / 2 := by
        rw [pow_succ, div_mul_eq_div_div]
        ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [step j]

/-- The analogous one-sided halving recurrence for omitted colours at a vertex. -/
theorem bounded_omission_error (o : ℕ → ℝ) {err : ℝ} (herr : 0 ≤ err)
    (step : ∀ j, o (j + 1) ≤ o j / 2 + err) :
    ∀ j, o j ≤ o 0 / (2 : ℝ) ^ j + 2 * err := by
  intro j
  induction j with
  | zero => simp; linarith
  | succ j ih =>
      rw [pow_succ, div_mul_eq_div_div]
      linarith [step j]

/-- If a pair started above the heavy-support cutoff, the pair still has
    more than two copies just before the repair of any permitted split. -/
theorem heavy_pair_before_repair (a : ℕ → ℝ) {β μ M : ℝ} (hβ : 0 < β)
    (hinit : β * μ ≤ a 0) (hM : 4 < β * M)
    (step : ∀ j, |a (j + 1) - a j / 2| ≤ 3 / 2)
    (j : ℕ) (hcut : M ≤ μ / (2 : ℝ) ^ (j + 1))
    (r : ℝ) (hr : |r - a j / 2| ≤ 1 / 2) : 2 < r := by
  have h₁ := (abs_le.mp (bounded_multiplicity_error a step j)).1
  have h₂ := (abs_le.mp hr).1
  have hpos : 0 < (2 : ℝ) ^ (j + 1) := by positivity
  have h₃ := div_le_div_of_nonneg_right hinit hpos.le
  simp only [pow_succ, div_mul_eq_div_div] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hcut hβ.le
  rw [← mul_div_assoc, pow_succ, div_mul_eq_div_div] at h₄
  linarith

/-- The last level of splitting has bounded multiplicity, independently of the
    initial multiplicity once `μ / 2^j < 2M`. -/
theorem leaf_multiplicity_le (a : ℕ → ℝ) {μ M : ℝ} (ha : a 0 ≤ μ)
    (step : ∀ j, |a (j + 1) - a j / 2| ≤ 3 / 2) (j : ℕ)
    (hfinal : μ / (2 : ℝ) ^ j < 2 * M) : a j < 2 * M + 3 := by
  have h₁ := (abs_le.mp (bounded_multiplicity_error a step j)).2
  have h₂ := div_le_div_of_nonneg_right ha (by positivity : 0 ≤ (2 : ℝ) ^ j)
  linarith

end Stiebitz
