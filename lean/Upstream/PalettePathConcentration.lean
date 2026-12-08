import StiebitzOverfull.PaletteLayerSample
import Overfull.V69BoundedDifferencesProduct

/-! The McDiarmid and union-bound steps for the manuscript's independent
simple-layer allocations. The tests may use overlapping coordinate sets. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Classical

namespace Stiebitz.PalettePathConcentration

open Overfull.V69.BoundedDifferences

variable {I : Type*} [Fintype I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]

/-- The finite-product bounded-differences inequality on any coordinate index. -/
theorem product_mgf_indexed (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, X i) → ℝ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (change : BoundedChanges f c) (t : ℝ) :
    (∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ) ≤
      Real.exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let E := MeasurableEquiv.piCongrLeft X e
  let ν (j : Fin (Fintype.card I)) := μ (e j)
  let : ∀ j : Fin (Fintype.card I), IsProbabilityMeasure (ν j) :=
    fun j => inferInstanceAs (IsProbabilityMeasure (μ (e j)))
  have pres := measurePreserving_piCongrLeft (α := X) μ e
  have hm (g : (∀ i, X i) → ℝ) : (∫ x, g (E x) ∂Measure.pi ν) =
      ∫ y, g y ∂Measure.pi μ := pres.integral_comp' g
  have hchg : BoundedChanges (fun x => f (E x)) (c ∘ e) := by
    intro i x y off
    apply change (e i)
    intro j hj
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [E, MeasurableEquiv.piCongrLeft_apply_apply]
    exact off j (fun h => hj (congrArg e h))
  have h := product_mgf ν (fun x => f (E x)) (c ∘ e) (fun i => hc (e i)) hchg t
  rw [hm f, hm (fun y => Real.exp (t * (f y - ∫ z, f z ∂Measure.pi μ)))] at h
  simpa only [Function.comp_apply, e.sum_comp (fun i => c i ^ 2)] using h

/-- A one-sided tail bound with a positive upper bound on squared changes. -/
theorem product_lower_tail (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, X i) → ℝ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (change : BoundedChanges f c) {a S : ℝ}
    (apos : 0 < a) (Spos : 0 < S) (cap : (∑ i, c i ^ 2) ≤ S) :
    (Measure.pi μ).real {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - a} ≤ Real.exp (-2 * a ^ 2 / S) := by
  let M := ∫ y, f y ∂Measure.pi μ
  let v : ℝ≥0 := ⟨S / 4, by positivity⟩
  have hg : HasSubgaussianMGF (fun x => f x - M) v (Measure.pi μ) := by
    refine ⟨fun _ => Integrable.of_finite, fun t => ?_⟩
    apply (product_mgf_indexed μ f c hc change t).trans
    apply Real.exp_le_exp.mpr
    change (t ^ 2 * (∑ i, c i ^ 2) / 8) ≤ S / 4 * t ^ 2 / 2
    nlinarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg t)]
  have tail := hg.neg.measure_ge_le apos.le
  have eq : (-a ^ 2) / (2 * (v : ℝ)) = -2 * a ^ 2 / S := by
    change (-a ^ 2) / (2 * (S / 4)) = _
    field_simp [Spos.ne']
    ring
  rw [eq] at tail
  have sets : {x | a ≤ (-(fun x => f x - M)) x} = {x | f x ≤ M - a} := by
    ext x
    change (a ≤ -(f x - M)) ↔ f x ≤ M - a
    constructor <;> intro h <;> linarith
  rwa [sets] at tail

/-- A common outcome for all the tests, provided their exponential failure
estimates have total less than one. Upper-tail tests can be included by
negating their statistic. -/
theorem exists_simultaneous_product_lower {J : Type*} [Fintype J]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (test : J → (∀ i, X i) → ℝ) (c : J → I → ℝ)
    (threshold margin cap : J → ℝ) (hc : ∀ j i, 0 ≤ c j i)
    (change : ∀ j, BoundedChanges (test j) (c j))
    (marginPos : ∀ j, 0 < margin j) (capPos : ∀ j, 0 < cap j)
    (caps : ∀ j, (∑ i, c j i ^ 2) ≤ cap j)
    (means : ∀ j, threshold j + margin j ≤ ∫ y, test j y ∂Measure.pi μ)
    (budget : (∑ j, Real.exp (-2 * (margin j) ^ 2 / cap j)) < 1) :
    ∃ x, ∀ j, threshold j < test j x := by
  let fail (j : J) := {x | test j x ≤ (∫ y, test j y ∂Measure.pi μ) - margin j}
  have htotal : (Measure.pi μ).real (⋃ j, fail j) < 1 := by
    apply (measureReal_iUnion_fintype_le fail).trans_lt
    apply (Finset.sum_le_sum (g := fun j => Real.exp (-2 * (margin j) ^ 2 / cap j)) _).trans_lt budget
    exact fun j _ => product_lower_tail μ (test j) (c j) (hc j) (change j) (marginPos j)
      (capPos j) (caps j)
  have outcome : ∃ x, x ∉ ⋃ j, fail j := by
    by_contra! h
    rw [Set.eq_univ_of_forall h] at htotal
    simp at htotal
  obtain ⟨x, hx⟩ := outcome
  refine ⟨x, fun j => ?_⟩
  have hx' : ¬ test j x ≤ (∫ y, test j y ∂Measure.pi μ) - margin j :=
    fun h => hx (Set.mem_iUnion.mpr ⟨j, h⟩)
  linarith only [lt_of_not_ge hx', means j]

open PalettePathSampling PaletteLayerSample

/-- The joint lower bounds for path counts and two-sided deviations for
single-coordinate rows, on the same allocation. -/
theorem exists_patterns_and_rows {J K : Type*} [Fintype J] [Fintype K] [DecidableEq I]
    {W : J → Type*} (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (paths : ∀ j, Finset (W j)) (support : ∀ j, W j → Finset I)
    (good : ∀ j, W j → (i : I) → Set (X i))
    (row : K → Finset I) (event : K → (i : I) → Set (X i))
    (threshold margin cap : J → ℝ) {ε N : ℝ}
    (marginPos : ∀ j, 0 < margin j) (capPos : ∀ j, 0 < cap j)
    (hε : 0 < ε) (hN : 0 < N)
    (caps : ∀ j, (∑ i, patternInfluence (paths j) (support j) i ^ 2) ≤ cap j)
    (means : ∀ j, threshold j + margin j ≤
      ∑ w ∈ paths j, ∏ i ∈ support j w, (μ i).real (good j w i))
    (rowCaps : ∀ k, ((row k).card : ℝ) ≤ N)
    (budget : (∑ j, Real.exp (-2 * (margin j) ^ 2 / cap j)) +
      (2 * (Fintype.card K : ℝ)) * Real.exp (-2 * ε ^ 2 / N) < 1) :
    ∃ x : ∀ i, X i,
      (∀ j, threshold j < (patternCount (paths j) (support j) (good j) x : ℝ)) ∧
      ∀ k, |(coordinateCount (row k) (event k) x : ℝ) - ∑ i ∈ row k, (μ i).real (event k i)| < ε := by
  let P := J ⊕ (K × Bool)
  let e (k : K) := ∑ i ∈ row k, (μ i).real (event k i)
  let d (k : K) (x : ∀ i, X i) := (coordinateCount (row k) (event k) x : ℝ) - e k
  let test : P → (∀ i, X i) → ℝ := Sum.elim
    (fun j x => patternCount (paths j) (support j) (good j) x)
    (fun k x => if k.2 then d k.1 x else -d k.1 x)
  let chg : P → I → ℝ := Sum.elim (fun j => patternInfluence (paths j) (support j))
    (fun k i => if i ∈ row k.1 then 1 else 0)
  let A : P → ℝ := Sum.elim margin (fun _ => ε)
  let B : P → ℝ := Sum.elim cap (fun _ => N)
  let level : P → ℝ := Sum.elim threshold (fun _ => -ε)
  have hB (j : P) : 0 < B j := by cases j with
    | inl j => exact capPos j
    | inr _ => exact hN
  have hA (j : P) : 0 < A j := by cases j with
    | inl j => exact marginPos j
    | inr _ => exact hε
  have hchg (j : P) : BoundedChanges (test j) (chg j) := by
    cases j with
    | inl j => exact patternCount_bounded_change (paths j) (support j) (good j)
    | inr k =>
      intro i x y off
      have h := coordinateCount_bounded_change (row k.1) (event k.1) i x y off
      change |(if k.2 then d k.1 x else -d k.1 x) -
        (if k.2 then d k.1 y else -d k.1 y)| ≤ (if i ∈ row k.1 then 1 else 0)
      by_cases hk : k.2
      · simp only [if_pos hk]
        convert h using 2
        dsimp [d]
        ring
      · simp only [if_neg hk]
        rw [show -d k.1 x - -d k.1 y = -(d k.1 x - d k.1 y) by ring, abs_neg]
        convert h using 2
        dsimp [d]
        ring
  have hc (j : P) (i : I) : 0 ≤ chg j i := by
    cases j with
    | inl _ => exact Nat.cast_nonneg _
    | inr k =>
      change 0 ≤ (if i ∈ row k.1 then (1 : ℝ) else 0)
      split_ifs <;> norm_num
  have hCaps (j : P) : (∑ i, (chg j i)^2) ≤ B j := by
    cases j with
    | inl j => exact caps j
    | inr k =>
      have heq : (∑ i : I, (if i ∈ row k.1 then (1 : ℝ) else 0)^2) = (row k.1).card := by
        simp_rw [ite_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        rw [← Finset.sum_filter]
        simp
      change (∑ i : I, (if i ∈ row k.1 then (1 : ℝ) else 0)^2) ≤ N
      exact heq.le.trans (rowCaps k.1)
  have hd (k : K) : (∫ x, d k x ∂Measure.pi μ) = 0 := by
    dsimp only [d]
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_coordinateCount]
    simp [e]
  have hMeans (j : P) : level j + A j ≤ ∫ y, test j y ∂Measure.pi μ := by
    cases j with
    | inl j =>
      change threshold j + margin j ≤ ∫ y, (patternCount (paths j) (support j) (good j) y : ℝ) ∂Measure.pi μ
      rw [integral_patternCount]
      exact means j
    | inr k =>
      change -ε + ε ≤ ∫ y, (if k.2 then d k.1 y else -d k.1 y) ∂Measure.pi μ
      by_cases hk : k.2
      · simp only [if_pos hk, hd, neg_add_cancel, le_refl]
      · simp only [if_neg hk, integral_neg, hd, neg_zero, neg_add_cancel, le_refl]
  have hbudget : (∑ j : P, Real.exp (-2 * (A j)^2 / B j)) < 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ j, Real.exp (-2 * (margin j)^2 / cap j)) +
      (∑ _k : K × Bool, Real.exp (-2 * ε^2 / N)) < 1
    simpa [Fintype.card_prod, mul_comm, mul_left_comm] using budget
  obtain ⟨x, hx⟩ := exists_simultaneous_product_lower μ test chg level A B hc hchg
    hA hB hCaps hMeans hbudget
  refine ⟨x, fun j => hx (.inl j), fun k => ?_⟩
  have lower : -ε < d k x := hx (.inr (k, true))
  have upper : -ε < -d k x := hx (.inr (k, false))
  exact abs_lt.mpr ⟨lower, by linarith only [upper]⟩

#audit_mathlib_axioms product_mgf_indexed
#audit_mathlib_axioms exists_simultaneous_product_lower
#audit_mathlib_axioms exists_patterns_and_rows

end Stiebitz.PalettePathConcentration
