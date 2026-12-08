import StiebitzOverfull.BoundarySize

/-! The numerical margins needed after decomposition into compatible circuits.
The error 124 includes the extra colour allowed by the ambient exception. -/

namespace Stiebitz

theorem boundary_multiplicity_margin {q μ : ℕ} (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ) :
    10 ^ 9 * (μ : ℚ) * ((boundaryRecordLimit : ℚ) + 1) ^ 2 ≤
      boundaryEdgeFraction * boundaryReserveFraction * (q : ℚ) := by
  have hp : (0 : ℚ) < μ := by exact_mod_cast (show 0 < μ by omega)
  have h := (le_div_iff₀ hp).mp hD
  have haρ : 0 < boundaryEdgeFraction * boundaryReserveFraction :=
    mul_pos boundaryEdgeFraction_pos boundaryReserveFraction_pos
  have heq : boundaryEdgeFraction * boundaryReserveFraction * boundaryDegreeRatio =
      (10 : ℚ) ^ 9 * ((boundaryRecordLimit : ℚ) + 1) ^ 2 := by
    unfold boundaryDegreeRatio
    rw [mul_comm, div_mul_cancel₀ _ haρ.ne']
  calc
    _ = (boundaryEdgeFraction * boundaryReserveFraction * boundaryDegreeRatio) * μ := by rw [heq]; ring
    _ = (boundaryEdgeFraction * boundaryReserveFraction) * (boundaryDegreeRatio * μ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h haρ.le

theorem boundary_restore_ratio {q μ : ℕ} (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ) : 5 * (μ : ℚ) < boundaryEdgeFraction * (q : ℚ) := by
  have hμ' : (1 : ℚ) ≤ μ := by exact_mod_cast hμ
  have hM : (1 : ℚ) ≤ ((boundaryRecordLimit : ℚ) + 1) ^ 2 := by
    have hM : (0 : ℚ) ≤ boundaryRecordLimit := by positivity
    nlinarith [sq_nonneg (boundaryRecordLimit : ℚ)]
  have hlarge := boundary_multiplicity_margin hμ hD
  have hρ := mul_le_mul_of_nonneg_right boundaryReserveFraction_le_one
    (show 0 ≤ boundaryEdgeFraction * (q : ℚ) from mul_nonneg boundaryEdgeFraction_pos.le (by positivity))
  have hp := mul_le_mul_of_nonneg_left hM (show (0 : ℚ) ≤ 10 ^ 9 * μ by positivity)
  nlinarith only [hlarge, hρ, hp, hμ']

theorem boundary_error_le_reserve_div_thousand {q μ : ℕ}
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ) :
    (μ : ℚ) * boundaryRecordLimit + 124 ≤ boundaryReserveFraction * (q : ℚ) / 1000 := by
  have hμ' : (1 : ℚ) ≤ μ := by exact_mod_cast hμ
  have hM₀ : (0 : ℚ) ≤ boundaryRecordLimit := by positivity
  have hM : (boundaryRecordLimit : ℚ) + 1 ≤ ((boundaryRecordLimit : ℚ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (boundaryRecordLimit : ℚ)]
  have hlarge := boundary_multiplicity_margin hμ hD
  have ha := mul_le_mul_of_nonneg_right boundaryEdgeFraction_le_one
    (show 0 ≤ boundaryReserveFraction * (q : ℚ) from mul_nonneg boundaryReserveFraction_pos.le (by positivity))
  have hp := mul_le_mul_of_nonneg_left hM (show (0 : ℚ) ≤ 10 ^ 9 * μ by positivity)
  have hMq : (μ : ℚ) * boundaryRecordLimit ≤ (μ : ℚ) * (boundaryRecordLimit + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hμM : (μ : ℚ) ≤ (μ : ℚ) * (boundaryRecordLimit + 1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1 : ℚ) ≤ boundaryRecordLimit + 1 by linarith) (show (0 : ℚ) ≤ μ by positivity)
  nlinarith only [hlarge, ha, hp, hMq, hμM, hμ']

/-- The strict margins in the Hall pairing of types, greedy insertion of
circuits, avoidance of exception endpoints, and reinstatement of omitted edges. -/
theorem boundary_recolouring_margins {q μ : ℕ} (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (s d : ℚ) (hs : boundaryReserveFraction * q ≤ s)
    (hd : d ≤ 3 * boundarySwitchWeight * s + (μ : ℚ) * boundaryRecordLimit + 124) :
    16 * d < s - 124 ∧ 10 * d < s ∧
      20 * (3 * boundarySwitchWeight * s + (μ : ℚ) * boundaryRecordLimit) < s - 123 ∧
      2 * d + 82 * boundaryEdgeFraction * (q : ℚ) < s := by
  have herr : (μ : ℚ) * boundaryRecordLimit + 124 ≤ s / 1000 :=
    (boundary_error_le_reserve_div_thousand hμ hD).trans (by linarith)
  have hμM : (0 : ℚ) ≤ (μ : ℚ) * boundaryRecordLimit := by positivity
  have ha : boundaryEdgeFraction * (q : ℚ) ≤ s / 10 ^ 10 := by
    unfold boundaryEdgeFraction boundarySwitchWeight
    linarith
  unfold boundarySwitchWeight at hd ⊢
  norm_num at hd ha ⊢
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · linarith

end Stiebitz
