import StiebitzOverfull.AxiomAudit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Both exponential tails of the initial simple-layer experiment are
summable over the relevant polynomially many tests as the block grows. -/

open Filter Topology

namespace Stiebitz.PaletteLayerBudget

theorem cubic_root_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem two_thirds_eq_square {x : ℝ} (hx : 0 ≤ x) :
    x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  norm_num

/-- The path-count tail from the manuscript is exponential in the block
scale because the square of the margin has one extra factor of `m` over
the sum of the squared influences. -/
theorem path_tail_exponent {m γ C : ℝ} (hm : 0 < m) (hC : C ≠ 0) {n : ℕ} (hn : 0 < n) :
    -2 * (γ * m ^ n) ^ 2 / (C * m ^ (2 * n - 1)) = -(2 * γ ^ 2 / C) * m := by
  have hex : 2 * n - 1 + 1 = n * 2 := by omega
  have hpow : m ^ n * m ^ n = m ^ (2 * n - 1) * m := by
    rw [← pow_succ, hex, pow_mul, pow_two]
  field_simp [hC, hm.ne']
  nlinarith only [hpow]

/-- At error `m^(2/3)`, a row with linearly many indicators has a negative
exponent proportional to `m^(1/3)`. -/
theorem row_tail_exponent {m C : ℝ} (hm : 0 < m) (hC : C ≠ 0) :
    -2 * (m ^ (2 / 3 : ℝ)) ^ (2 : ℕ) / (C * m) = -(2 / C) * m ^ (1 / 3 : ℝ) := by
  let u := m ^ (1 / 3 : ℝ)
  have hpow : u ^ (3 : ℕ) = m := cubic_root_pow_three hm.le
  rw [two_thirds_eq_square hm.le]
  change -2 * (u ^ (2 : ℕ)) ^ (2 : ℕ) / (C * m) = -(2 / C) * u
  rw [← hpow]
  have hu : 0 < u := Real.rpow_pos_of_pos hm _
  field_simp [hC, hu.ne']

/-- The union bound used for quadratic many path tests and linear many
degree or palette tests. The constants are fixed for fixed multiplicity
and path length. -/
theorem exists_large_union_budget (pathCount rowCount c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      pathCount * (m : ℝ) ^ (2 : ℕ) * Real.exp (-c * m) +
      rowCount * (m : ℝ) * Real.exp (-d * (m : ℝ) ^ (1 / 3 : ℝ)) < 1 := by
  have hpath : Tendsto (fun x : ℝ => pathCount * x ^ (2 : ℕ) * Real.exp (-c * x)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := pathCount)).mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc)
    simpa [Real.rpow_two, mul_assoc] using h
  have hrowBase : Tendsto
      (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) * Real.exp (-d * x ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 d hd).comp
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num))
    change Tendsto (fun x : ℝ => (x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) *
      Real.exp (-d * x ^ (1 / 3 : ℝ))) atTop (𝓝 0) at h
    refine h.congr (fun x => ?_)
    rw [← Real.rpow_natCast]
    norm_num
  have hrow : Tendsto (fun x : ℝ => rowCount * x * Real.exp (-d * x ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := rowCount)).mul hrowBase
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [cubic_root_pow_three hx, mul_assoc]
  have h := (hpath.add hrow).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  rw [add_zero] at h
  have eventual := h.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp eventual
  exact ⟨max 1 m₁, le_max_left .., fun m hm => hm₁ m ((le_max_right ..).trans hm)⟩

#audit_mathlib_axioms path_tail_exponent
#audit_mathlib_axioms row_tail_exponent
#audit_mathlib_axioms exists_large_union_budget

end Stiebitz.PaletteLayerBudget
