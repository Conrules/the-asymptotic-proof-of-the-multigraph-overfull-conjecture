import StiebitzOverfull.BoundaryContracts
import StiebitzOverfull.BoundarySlack

namespace Stiebitz

theorem boundaryReserveFraction_pos : 0 < boundaryReserveFraction := by
  unfold boundaryReserveFraction boundarySwitchWeight
  positivity

theorem boundaryReserveFraction_le_one : boundaryReserveFraction ≤ 1 := by
  have hp : (boundarySwitchWeight / 10) ^ boundaryRecordLimit ≤ (1 : ℚ) :=
    pow_le_one₀ (by unfold boundarySwitchWeight; norm_num) (by unfold boundarySwitchWeight; norm_num)
  unfold boundaryReserveFraction
  linarith

theorem boundaryEdgeFraction_pos : 0 < boundaryEdgeFraction := by
  unfold boundaryEdgeFraction boundarySwitchWeight
  exact div_pos (mul_pos boundaryReserveFraction_pos (by norm_num)) (by norm_num)

theorem boundaryEdgeFraction_le_one : boundaryEdgeFraction ≤ 1 := by
  unfold boundaryEdgeFraction boundarySwitchWeight
  linarith [boundaryReserveFraction_le_one]

theorem boundaryTolerance_lt_half : boundaryTolerance < 1 / 2 := by
  unfold boundaryTolerance
  linarith [boundaryEdgeFraction_le_one]

theorem boundaryDegreeRatio_gt_720 : (720 : ℚ) < boundaryDegreeRatio := by
  have hd₀ : 0 < boundaryEdgeFraction * boundaryReserveFraction :=
    mul_pos boundaryEdgeFraction_pos boundaryReserveFraction_pos
  have hd₁ : boundaryEdgeFraction * boundaryReserveFraction ≤ 1 := by
    calc
      _ ≤ 1 * boundaryReserveFraction :=
        mul_le_mul_of_nonneg_right boundaryEdgeFraction_le_one boundaryReserveFraction_pos.le
      _ ≤ _ := by simpa using boundaryReserveFraction_le_one
  have hn : (1 : ℚ) ≤ ((boundaryRecordLimit : ℚ) + 1) ^ 2 := by
    have h : (0 : ℚ) ≤ (boundaryRecordLimit : ℚ) := by positivity
    nlinarith [sq_nonneg (boundaryRecordLimit : ℚ)]
  unfold boundaryDegreeRatio
  apply (lt_div_iff₀ hd₀).mpr
  nlinarith only [hd₁, hn]

namespace Multigraph

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E)

/-- The exceptional five-label cut retains strict slack after the maximum
six-copy error contributed by unmatched deficit leaves. -/
theorem ambient_cut_slack_gt_six_of_degree {q μ : ℕ} (hμ : 1 ≤ μ)
    (hm : G.maxMultiplicity ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    {X Y : Finset V} (hr : ∀ v ∈ X, G.degree v = q) (hYX : Y ⊆ X) (hY : Y.card ≤ 3)
    (hX₁ : ((q : ℚ) / μ) / 2 ≤ (X.card : ℚ)) (hX₂ : (X.card : ℚ) ≤ (q : ℚ) / μ + 19 / 20) :
    6 < ((G.cutEdges X).card : ℤ) - 2 * ((G.betweenEdges Y Xᶜ).card : ℤ) := by
  let D : ℚ := (q : ℚ) / μ
  have hμ' : (1 : ℚ) ≤ (μ : ℚ) := by exact_mod_cast hμ
  have hq : (μ : ℚ) * D = q := by
    dsimp [D]
    field_simp
  have h := ambient_endpoint_slack_gt_six D μ X.card Y.card hμ' (boundaryDegreeRatio_gt_720.trans_le hD)
    hX₁ hX₂ (by positivity) (by exact_mod_cast hY)
  rw [hq] at h
  have hCount := G.shore_selected_slack_lower_of_degree hm hr hYX
  have hCount' : (q : ℚ) * ((X.card : ℚ) - 2 * (Y.card : ℚ)) -
      (μ : ℚ) * ((X.card : ℚ) - (Y.card : ℚ)) * ((X.card : ℚ) - (Y.card : ℚ) - 1) ≤
      ((G.cutEdges X).card : ℚ) - 2 * ((G.betweenEdges Y Xᶜ).card : ℚ) := by exact_mod_cast hCount
  exact_mod_cast (h.trans_le hCount')

theorem ambient_regular_cut_slack_gt_six {q μ : ℕ} (hμ : 1 ≤ μ) (hr : G.Regular q)
    (hm : G.maxMultiplicity ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    {X Y : Finset V} (hYX : Y ⊆ X) (hY : Y.card ≤ 3)
    (hX₁ : ((q : ℚ) / μ) / 2 ≤ (X.card : ℚ)) (hX₂ : (X.card : ℚ) ≤ (q : ℚ) / μ + 19 / 20) :
    6 < ((G.cutEdges X).card : ℤ) - 2 * ((G.betweenEdges Y Xᶜ).card : ℤ) :=
  G.ambient_cut_slack_gt_six_of_degree hμ hm hD (fun v _ => hr v) hYX hY hX₁ hX₂

end Multigraph

end Stiebitz
