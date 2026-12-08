import StiebitzOverfull.PaletteLayerCompletion
import Mathlib.Tactic.FieldSimp

/-! The fixed-multiplicity statement follows from the uniform statement by
using the minimum positive bundle size as the heavy threshold. -/

namespace Stiebitz

theorem fixedMultiplicityPalette_of_uniform (uniform : UniformMultiplicityPalette) :
    FixedMultiplicityPalette := by
  intro μ hμ b hb L hodd hL
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hμ.ne'
  let β : ℝ := (μ : ℝ)⁻¹
  have hβ : 0 < β := inv_pos.mpr hμ'
  have hβ1 : β ≤ 1 := (inv_le_one₀ hμ').mpr hμ1
  obtain ⟨η, M, hη, solve⟩ := uniform β b hβ hβ1 hb L hodd hL
  refine ⟨η, M, hη, ?_⟩
  intro V E _ _ _ G K q P hcap hM hgeom hwalk hpal
  have hrel (u v : V) (h : G.simpleSupport.Adj u v) : G.heavyAdj β μ u v := by
    refine ⟨G.simpleSupport.ne_of_adj h, ?_⟩
    have hone : β * μ = 1 := inv_mul_cancel₀ hμ'.ne'
    rw [hone]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (show 0 < G.multiplicity u v from h))
  apply solve G K q μ P hμ hcap hM hgeom (K.hasWalks_mono hrel hwalk)
  refine ⟨hpal.size, fun v => (hpal.vertex_limit v).trans ?_, hpal.colour_limit⟩
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ1 hη.le)
      (Nat.cast_nonneg K.scale : (0 : ℝ) ≤ K.scale)

end Stiebitz
