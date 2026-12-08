import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

/-! The deterministic extreme-point step in the uniform palette splitting argument. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteFractional

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- The coordinates that are strictly between the two integral values. -/
noncomputable def fractional (z : I → ℝ) : Finset I :=
  univ.filter (fun i => 0 < z i ∧ z i < 1)

omit [DecidableEq I] in
@[simp] theorem mem_fractional (z : I → ℝ) (i : I) :
    i ∈ fractional z ↔ 0 < z i ∧ z i < 1 := by
  classical
  simp [fractional]

private def extendZero (S : Finset I) : (S → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun z i := if hi : i ∈ S then z ⟨i,hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]

omit [Fintype I] in
private theorem extendZero_injective (S : Finset I) : Function.Injective (extendZero S) := by
  intro x y h
  funext i
  simpa [extendZero, i.property] using congrFun h i.val

omit [Fintype I] in
private theorem exists_kernel_on (A : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (S : Finset I)
    (hS : Fintype.card J < S.card) :
    ∃ d : I → ℝ, A d = 0 ∧ d ≠ 0 ∧ ∀ i ∉ S, d i = 0 := by
  classical
  let T := A.comp (extendZero S)
  have hn : ¬ Function.Injective T := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi, Fintype.card_coe] at h
    exact (not_le_of_gt hS) h
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨u,v,huv,hne⟩ := hn
  have hzero : T (u-v) = 0 := by rw [map_sub, huv, sub_self]
  refine ⟨(extendZero S) (u-v), hzero, ?_, ?_⟩
  · intro h
    rw [← map_zero (extendZero S)] at h
    exact (sub_ne_zero.mpr hne) (extendZero_injective S h)
  · intro i hi
    simp [extendZero, hi]

omit [DecidableEq I] in
private theorem room_in_box (z d : I → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (hf : (fractional z).Nonempty) (hd : ∀ i ∉ fractional z, d i = 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ i, (z - r • d) i ∈ Set.Icc 0 1) ∧ (∀ i, (z + r • d) i ∈ Set.Icc 0 1) := by
  classical
  let S := fractional z
  let gap : I → ℝ := fun i => min (z i) (1-z i) / (|d i| + 1)
  have hden (i : I) : 0 < |d i| + 1 := by positivity
  have hgap (i : I) (hi : i ∈ S) : 0 < gap i := by
    obtain ⟨ha,hb⟩ := (mem_fractional z i).mp hi
    exact div_pos (lt_min ha (sub_pos.mpr hb)) (hden i)
  have hn : (S.image gap).Nonempty := hf.image gap
  let r := (S.image gap).min' hn
  have hr0 : 0 < r := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image gap) hn)
    change 0 < (S.image gap).min' hn
    rw [← he]
    exact hgap i hi
  have htwo (i : I) : (z - r • d) i ∈ Set.Icc 0 1 ∧ (z + r • d) i ∈ Set.Icc 0 1 := by
    by_cases hi : i ∈ S
    · have hr : r ≤ gap i := Finset.min'_le _ _ (Finset.mem_image_of_mem gap hi)
      have hm : r * (|d i| + 1) ≤ min (z i) (1-z i) := (le_div_iff₀ (hden i)).mp hr
      have habs : |r * d i| ≤ min (z i) (1-z i) := by
        rw [abs_mul, abs_of_nonneg hr0.le]
        linarith
      obtain ⟨hlo,hhi⟩ := abs_le.mp habs
      have h₁ := min_le_left (z i) (1-z i)
      have h₂ := min_le_right (z i) (1-z i)
      change (0 ≤ z i - r * d i ∧ z i - r * d i ≤ 1) ∧
        (0 ≤ z i + r * d i ∧ z i + r * d i ≤ 1)
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · have hk := hd i hi
      simpa [hk, Pi.smul_apply] using hz i
  exact ⟨r,hr0,fun i => (htwo i).1, fun i => (htwo i).2⟩

/-- Fixing any finite collection of linear row sums, one can retain feasibility in the
    unit cube while leaving at most as many fractional coordinates as rows. -/
theorem exists_with_few_fractional (A : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (x : I → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ y : I → ℝ, (∀ i, y i ∈ Set.Icc 0 1) ∧ A y = A x ∧
      (fractional y).card ≤ Fintype.card J := by
  classical
  let C : Set (I → ℝ) := {z | (∀ i, z i ∈ Set.Icc 0 1) ∧ A z = A x}
  have hc : IsCompact C := by
    have hbox : IsCompact {z : I → ℝ | ∀ i, z i ∈ Set.Icc 0 1} :=
      isCompact_pi_infinite (fun _ => isCompact_Icc)
    have hclosed : IsClosed {z : I → ℝ | A z = A x} :=
      isClosed_singleton.preimage A.continuous_of_finiteDimensional
    exact hbox.inter_right hclosed
  obtain ⟨y,hy⟩ := hc.extremePoints_nonempty ⟨x,hx,rfl⟩
  obtain ⟨hyC,hyext⟩ := mem_extremePoints_iff_left.mp hy
  refine ⟨y,hyC.1,hyC.2,?_⟩
  by_contra! hlt
  obtain ⟨d,hd,hd0,houtside⟩ := exists_kernel_on A (fractional y) hlt
  have hfrac : (fractional y).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r,hr,hminus,hplus⟩ := room_in_box y d hyC.1 hfrac houtside
  have hm : y - r • d ∈ C := ⟨hminus, by simp [hd, hyC.2]⟩
  have hp : y + r • d ∈ C := ⟨hplus, by simp [hd, hyC.2]⟩
  have he := hyext _ hm _ hp (mem_openSegment_sub_add (𝕜 := ℝ) y (r • d))
  apply hd0
  funext i
  have hi := congrFun he i
  change y i - r * d i = y i at hi
  have hzero : r * d i = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left hr.ne'

omit [DecidableEq I] in
/-- The same statement for a matrix given by its real row coefficients. -/
theorem exists_preserve_row_sums (A : J → I → ℝ) (x : I → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ y : I → ℝ, (∀ i, y i ∈ Set.Icc 0 1) ∧
      (∀ j, (∑ i : I, A j i * y i) = ∑ i : I, A j i * x i) ∧
      (fractional y).card ≤ Fintype.card J := by
  classical
  let L := Matrix.mulVecLin (A : Matrix J I ℝ)
  obtain ⟨y,hy,hs,hc⟩ := exists_with_few_fractional L x hx
  exact ⟨y,hy,fun j => congrFun hs j,hc⟩

/-- For every vertex the palette and its complement are each halved exactly in the
    fractional solution; at most twice the number of vertices have to be rounded. -/
theorem half_palettes (P : J → Finset I) :
    ∃ y : I → ℝ, (∀ i, y i ∈ Set.Icc 0 1) ∧
      (∀ j, (∑ i ∈ P j, y i) = ((P j).card : ℝ) / 2 ∧
        (∑ i ∈ (univ \ P j), y i) = ((univ \ P j).card : ℝ) / 2) ∧
      (fractional y).card ≤ 2 * Fintype.card J := by
  classical
  let S : J × Bool → Finset I := fun j => if j.2 then P j.1 else univ \ P j.1
  let A : J × Bool → I → ℝ := fun j i => if i ∈ S j then 1 else 0
  obtain ⟨y,hy,hrows,hc⟩ := exists_preserve_row_sums A (fun _ => 1/2) (by intro; norm_num)
  have hs (j : J × Bool) : (∑ i ∈ S j, y i) = ((S j).card : ℝ) / 2 := by
    have h := hrows j
    simp only [A, ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at h
    simpa [div_eq_mul_inv] using h
  refine ⟨y,hy,fun j => ⟨?_,?_⟩,?_⟩
  · exact hs (j,true)
  · exact hs (j,false)
  · simpa [mul_comm] using hc

end Stiebitz.PaletteFractional

