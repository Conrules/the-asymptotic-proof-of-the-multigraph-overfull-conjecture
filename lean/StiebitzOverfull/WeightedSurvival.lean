import StiebitzOverfull.WeightedStop
import Mathlib.Analysis.Real.Sqrt

/-! Remove the high-deficit vertices from the stable cover partition. -/

open Finset
open scoped BigOperators

namespace Stiebitz.CoverPartition

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The surviving cover cells before projection back to the original graph. -/
structure SurvivingCells (w : UnitWeight X) (σ : X → X) (n : ℕ) (D : ℝ) (t : ℕ → ℝ) where
  index : ℕ
  index_lt : index < 20
  cellLabel : X → ℕ
  stable : Symmetric σ cellLabel
  removed : Finset X
  removed_symm : ∀ z, σ z ∈ removed ↔ z ∈ removed
  removed_card : (removed.card : ℝ) ≤ 9 * Real.sqrt (t index) * n
  degree_lower : ∀ i x, x ∈ cell cellLabel i \ removed →
    D - (18 * Real.sqrt (t index) * n) ≤ w.degreeInto (cell cellLabel i \ removed) x
  degree_upper : ∀ i x, w.degreeInto (cell cellLabel i \ removed) x ≤ D
  cut_lower : ∀ i (A : Finset X), A ⊆ cell cellLabel i \ removed → n ≤ 40 * A.card →
    n ≤ 40 * ((cell cellLabel i \ removed) \ A).card →
    t (index + 1) * (n : ℝ)^2 / 2 ≤ w.between A ((cell cellLabel i \ removed) \ A)
  no_small_cell : ∀ i, 10 * (cell cellLabel i).card ≤ n → cell cellLabel i \ removed = ∅

theorem exists_surviving_cells (w : UnitWeight X) (σ : X → X)
    (hσ : Function.Involutive σ) {n : ℕ} {D : ℝ} (hn : 0 < n) (hX : Fintype.card X = 2 * n)
    (hD : (n : ℝ) / 6 ≤ D) (hmax : ∀ z, w.degree z ≤ D) (t : ℕ → ℝ) (ht : Monotone t)
    (hpos : ∀ j ≤ 20, 0 < t j) (htiny : ∀ j ≤ 20, t j ≤ 1 / 1000000)
    (hgap : ∀ j < 20, 18 * Real.sqrt (t j) < t (j + 1) / 8)
    (hinitial : ∑ z : X, (D - w.degree z) ≤ t 0 * (n : ℝ)^2)
    (hw : ∀ x y, w.weight (σ x) (σ y) = w.weight x y) :
    Nonempty (SurvivingCells w σ n D t) := by
  obtain ⟨j, hj, f, hf, hcut, hbudget⟩ := exists_stable_partition w σ hσ hn hX hD hmax t ht htiny hinitial hw
  let p := 9 * Real.sqrt (t j) * (n : ℝ)
  have htj := hpos j hj.le
  have hp : 0 < p := by dsimp [p]; positivity
  have hp2 : p * p = 81 * t j * (n : ℝ)^2 := by
    calc
      _ = 81 * (Real.sqrt (t j))^2 * (n : ℝ)^2 := by dsimp [p]; ring
      _ = _ := by rw [Real.sq_sqrt htj.le]
  have hμ : 0 ≤ t j * (n : ℝ)^2 := by positivity
  have hqn : (j : ℝ) ≤ 20 := by exact_mod_cast hj.le
  have hbudget' : totalDeficit w f D ≤ p * p := by
    rw [hp2]
    have heq := mul_le_mul_of_nonneg_right (show (1 + 4 * (j : ℝ)) ≤ 81 by linarith) hμ
    nlinarith only [heq, hbudget]
  have hdeg (z : X) : internalDegree w f z ≤ D :=
    (w.degreeInto_mono (Finset.subset_univ _) z).trans (hmax z)
  let B := badVertices w f D p
  have hB := card_badVertices_le w f hp hdeg hbudget'
  refine ⟨⟨j, hj, f, hf, B, badVertices_involution w f σ hσ hf hw D p, hB, ?_, ?_, ?_, ?_⟩⟩
  · intro i x hx
    obtain ⟨hxi, hxB⟩ := Finset.mem_sdiff.mp hx
    have hh := degree_into_surviving_cell w f hB hxB
    rw [mem_cell.mp hxi] at hh
    have hp2' : 2 * p = 18 * Real.sqrt (t j) * n := by dsimp [p]; ring
    simpa only [hp2'] using hh
  · intro i x
    exact (w.degreeInto_mono (Finset.subset_univ _) x).trans (hmax x)
  · intro i A hA hl hr
    let C := cell f i
    have hpart : A ∪ ((C \ B) \ A) = C \ B := Finset.union_sdiff_of_subset hA
    have hdis : Disjoint A ((C \ B) \ A) := Finset.disjoint_left.mpr
      (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁)
    have hsize : C.card ≤ 2 * n := by rw [← hX]; exact Finset.card_le_univ _
    have hstop (S : Finset X) (hS : S ⊆ C) (hS₁ : n ≤ 40 * S.card) (hS₂ : n ≤ 40 * (C \ S).card) :=
      hcut i S hS hS₁ hS₂
    have hdown := w.between_surviving_cut_ge C B A ((C \ B) \ A) n
      (t (j + 1) * (n : ℝ)^2) p hsize hB hpart hdis hl hr hstop
    have hgap' : p * n ≤ (t (j + 1) * (n : ℝ)^2) / 2 := by
      have ht1 : 0 < t (j + 1) := hpos _ (by omega)
      have hs : 9 * Real.sqrt (t j) ≤ t (j + 1) / 2 := by linarith [hgap j hj]
      have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg (n : ℝ))
      dsimp [p]
      nlinarith only [hm]
    linarith
  · intro i hi
    have hroot : Real.sqrt (t j) ≤ 1 / 1000 := by
      calc
        _ ≤ Real.sqrt (1 / 1000000) := Real.sqrt_le_sqrt (htiny _ hj.le)
        _ = _ := by
          rw [show (1 / 1000000 : ℝ) = (1 / 1000)^2 by norm_num, Real.sqrt_sq (by positivity)]
    have hi' : 10 * ((cell f i).card : ℝ) ≤ n := by exact_mod_cast hi
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpn := mul_le_mul_of_nonneg_right hroot (show (0 : ℝ) ≤ n by positivity)
    have hsmall : ((cell f i).card : ℝ) < D - p := by dsimp [p]; linarith
    exact Finset.sdiff_eq_empty_iff_subset.mpr (subset_badVertices_of_small_cell w f i hsmall)

end Stiebitz.CoverPartition
