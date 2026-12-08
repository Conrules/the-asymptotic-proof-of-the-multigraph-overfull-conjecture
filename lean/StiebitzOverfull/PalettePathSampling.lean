import StiebitzOverfull.PaletteLayerProbability
import StiebitzOverfull.AxiomAudit
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Pi

/-! Product sampling of prescribed bundle patterns. The expectation treats each
path as a single event on its distinct bundles. The sensitivity bound counts
only paths using the resampled bundle. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace Stiebitz.PalettePathSampling

variable {I W : Type*} [DecidableEq I] {X : I → Type*}

noncomputable def patternCount (paths : Finset W) (support : W → Finset I)
    (good : W → (i : I) → Set (X i)) (x : ∀ i, X i) : ℕ :=
  (paths.filter fun w => ∀ i ∈ support w, x i ∈ good w i).card

noncomputable def patternInfluence (paths : Finset W) (support : W → Finset I) (i : I) : ℝ :=
  ((paths.filter fun w => i ∈ support w).card : ℝ)

/-- Only paths using the changed coordinate can enter or leave the count. -/
theorem patternCount_bounded_change (paths : Finset W) (support : W → Finset I)
    (good : W → (i : I) → Set (X i)) (i : I) (x y : ∀ i, X i)
    (off : ∀ j, j ≠ i → x j = y j) :
    |(patternCount paths support good x : ℝ) - patternCount paths support good y| ≤
      patternInfluence paths support i := by
  classical
  unfold patternCount patternInfluence
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro w _
  by_cases h : i ∈ support w
  · simp only [if_pos h]
    split_ifs <;> norm_num
  · have eq : (∀ j ∈ support w, x j ∈ good w j) ↔
        (∀ j ∈ support w, y j ∈ good w j) := by
      have same j (hj : j ∈ support w) : x j = y j := off j (by rintro rfl; exact h hj)
      exact ⟨fun h' j hj => same j hj ▸ h' j hj, fun h' j hj => (same j hj).symm ▸ h' j hj⟩
    simp [h, eq]

variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableSingletonClass (X i)]

/-- The success probability for a pattern on a finite set of coordinates is
the product of its marginal success probabilities. -/
theorem integral_pattern_indicator (μ : (i : I) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (support : Finset I) (good : (i : I) → Set (X i)) :
    (∫ x, if ∀ i ∈ support, x i ∈ good i then (1 : ℝ) else 0 ∂Measure.pi μ) =
      ∏ i ∈ support, (μ i).real (good i) := by
  classical
  let event := {x : ∀ i, X i | ∀ i ∈ support, x i ∈ good i}
  have hm : MeasurableSet event := (Set.toFinite event).measurableSet
  have eq : event = (support : Set I).pi good := rfl
  have hind (x : ∀ i, X i) :
      (if ∀ i ∈ support, x i ∈ good i then (1 : ℝ) else 0) =
        event.indicator (fun _ => (1 : ℝ)) x := by
    rw [Set.indicator_apply]
    rfl
  simp_rw [hind]
  change (∫ x, event.indicator (1 : (∀ i, X i) → ℝ) x ∂Measure.pi μ) = _
  rw [integral_indicator_one hm, eq, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  rfl

omit [DecidableEq I] in
/-- Linearity of expectation does not require the path events themselves to be
independent. Distinct coordinates are used within each individual path. -/
theorem integral_patternCount (μ : (i : I) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (paths : Finset W) (support : W → Finset I)
    (good : W → (i : I) → Set (X i)) :
    (∫ x, (patternCount paths support good x : ℝ) ∂Measure.pi μ) =
      ∑ w ∈ paths, ∏ i ∈ support w, (μ i).real (good w i) := by
  classical
  simp only [patternCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact Finset.sum_congr rfl (fun w _ => integral_pattern_indicator μ (support w) (good w))

omit [DecidableEq I] in
theorem integral_patternCount_lower (μ : (i : I) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (paths : Finset W) (support : W → Finset I)
    (good : W → (i : I) → Set (X i)) {θ : ℝ} (nonneg : 0 ≤ θ)
    (length : ℕ) (size : ∀ w ∈ paths, (support w).card = length)
    (prob : ∀ w ∈ paths, ∀ i ∈ support w, θ ≤ (μ i).real (good w i)) :
    (paths.card : ℝ) * θ ^ length ≤
      (∫ x, (patternCount paths support good x : ℝ) ∂Measure.pi μ) := by
  rw [integral_patternCount]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [← size w hw, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => nonneg) (prob w hw)

#audit_mathlib_axioms patternCount_bounded_change
#audit_mathlib_axioms integral_patternCount
#audit_mathlib_axioms integral_patternCount_lower

end Stiebitz.PalettePathSampling
