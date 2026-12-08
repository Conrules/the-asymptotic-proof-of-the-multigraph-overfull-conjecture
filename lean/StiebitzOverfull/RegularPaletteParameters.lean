import StiebitzOverfull.PaletteInterfaces

/-! The uniform palette parameters can be chosen before invoking the weighted
block theorem. This matches the order of choices in §3. -/

namespace Stiebitz

open Finset

/-- The uniform palette conclusion with its quantitative parameters fixed. -/
def UniformPaletteAt (β b : ℝ) (L : ℕ) (η : ℝ) (M : ℕ) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (K : PaletteGeometry V) (q μ : ℕ) (P : V → Finset (Fin q)),
    0 < μ → G.maxMultiplicity ≤ μ → M ≤ K.scale → K.respects G.simpleSupport.Adj →
    K.hasWalks (G.heavyAdj β μ) b L →
    PaletteConditions G.degree P K (η * μ * K.scale) (η * K.scale) → G.ExactPaletteColourable P

/-- The equality `b = β^(L-1)` fixes the heavy threshold uniquely. Thus the
partition tolerances can be functions of `b,L` before a partition is produced. -/
theorem exists_uniformPaletteParameters (uniform : UniformMultiplicityPalette) :
    ∃ (η : ℝ → ℕ → ℝ) (M : ℝ → ℕ → ℕ), (∀ b L, 0 < η b L) ∧
      ∀ (b β : ℝ) (L : ℕ), 0 < β → β ≤ 1 → b = β ^ (L - 1) → Odd L → 3 ≤ L →
        UniformPaletteAt β b L (η b L) (M b L) := by
  classical
  have pointwise (b : ℝ) (L : ℕ) : ∃ (η : ℝ) (M : ℕ), 0 < η ∧
      ∀ β : ℝ, 0 < β → β ≤ 1 → b = β ^ (L - 1) → Odd L → 3 ≤ L →
        UniformPaletteAt β b L η M := by
    by_cases hex : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ b = β ^ (L - 1) ∧ Odd L ∧ 3 ≤ L
    · obtain ⟨γ, hγ, hγ₁, hpower, hodd, hL⟩ := hex
      have hb : 0 < b := hpower.symm ▸ pow_pos hγ _
      obtain ⟨η, M, hη, hsolve⟩ := uniform γ b hγ hγ₁ hb L hodd hL
      refine ⟨η, M, hη, fun β hβ _ hh _ _ => ?_⟩
      have hpow : β ^ (L - 1) = γ ^ (L - 1) := hh.symm.trans hpower
      have hne : L - 1 ≠ 0 := by omega
      have heq : β = γ := le_antisymm
        (le_of_not_gt fun h => (pow_lt_pow_left₀ h hγ.le hne).ne hpow.symm)
        (le_of_not_gt fun h => (pow_lt_pow_left₀ h hβ.le hne).ne hpow)
      subst β
      exact @hsolve
    · exact ⟨1, 0, zero_lt_one, fun β hβ hβ₁ hp ho hl => (hex ⟨β, hβ, hβ₁, hp, ho, hl⟩).elim⟩
  choose η M hη hs using pointwise
  exact ⟨η, M, hη, fun b β L => hs b L β⟩

end Stiebitz
