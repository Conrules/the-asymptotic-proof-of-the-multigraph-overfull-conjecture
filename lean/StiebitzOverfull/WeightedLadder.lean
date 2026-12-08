import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Choice of the finite parameter list in the weighted block lemma. -/

open Function

namespace Stiebitz.CoverPartition

/-- A sufficiently large odd walk length at scale `t`. -/
noncomputable def blockWalkLength (t : ℝ) : ℕ := 2 * ⌈4 / t + 2⌉₊ + 1

theorem blockWalkLength_odd (t : ℝ) : Odd (blockWalkLength t) := ⟨⌈4 / t + 2⌉₊, rfl⟩

theorem blockWalkLength_lower (t : ℝ) : 8 / t + 5 ≤ (blockWalkLength t : ℝ) := by
  have h := Nat.le_ceil (4 / t + 2)
  simp only [blockWalkLength, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith [show 8 / t = 2 * (4 / t) by ring]

theorem blockWalkLength_at_least_three {t : ℝ} (ht : 0 < t) : 3 ≤ blockWalkLength t := by
  have h : (3 : ℝ) ≤ blockWalkLength t := by linarith [blockWalkLength_lower t,
    (show (0 : ℝ) ≤ 8 / t by positivity)]
  exact_mod_cast h

noncomputable def blockWalkCoefficient (t : ℝ) : ℝ := (t / 32) ^ (blockWalkLength t - 1)

theorem blockWalkCoefficient_bounds {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    0 < blockWalkCoefficient t ∧ blockWalkCoefficient t ≤ 1 := by
  unfold blockWalkCoefficient
  exact ⟨by positivity, pow_le_one₀ (by positivity) (by linarith)⟩

private noncomputable def upperScale (K : ℝ) : ℝ := min (1 / 1000000) (1 / K - 1 / 6)

private noncomputable def nextTolerance (K : ℝ) (ε : ℝ → ℕ → ℝ) (x : ℝ) : ℝ :=
  min (x / 8) <| min (ε (blockWalkCoefficient x) (blockWalkLength x)) <|
    min (1 / 100) <| min ((1 / K - 1 / ((⌊K⌋₊ : ℝ) + 1)) / 2) ((1 / K - 1 / 6) / 2)

private theorem nextTolerance_pos {K : ℝ} (hK : 1 < K) (hK' : K < 6)
    {ε : ℝ → ℕ → ℝ} (hε : ∀ b L, 0 < b → b ≤ 1 → Odd L → 3 ≤ L → 0 < ε b L)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) : 0 < nextTolerance K ε x := by
  have hKpos : 0 < K := by linarith
  have hgap := sub_pos.mpr (one_div_lt_one_div_of_lt hKpos (Nat.lt_floor_add_one K))
  have hgap' := sub_pos.mpr (one_div_lt_one_div_of_lt hKpos hK')
  obtain ⟨hb, hb'⟩ := blockWalkCoefficient_bounds hx hx'
  have hE := hε _ _ hb hb' (blockWalkLength_odd x) (blockWalkLength_at_least_three hx)
  unfold nextTolerance
  positivity

private noncomputable def previousScale (K : ℝ) (ε : ℝ → ℕ → ℝ) (x : ℝ) : ℝ :=
  min (x / 2) ((nextTolerance K ε x / 36)^2)

private theorem previousScale_spec {K : ℝ} (hK : 1 < K) (hK' : K < 6)
    {ε : ℝ → ℕ → ℝ} (hε : ∀ b L, 0 < b → b ≤ 1 → Odd L → 3 ≤ L → 0 < ε b L)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 < previousScale K ε x ∧ previousScale K ε x < x ∧
      18 * Real.sqrt (previousScale K ε x) < nextTolerance K ε x := by
  have hE := nextTolerance_pos hK hK' hε hx hx'
  have hp : 0 < previousScale K ε x := lt_min (by positivity) (by positivity)
  refine ⟨hp, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  have h := Real.sqrt_le_sqrt (min_le_right (x / 2) ((nextTolerance K ε x / 36)^2))
  rw [Real.sqrt_sq (by positivity)] at h
  change Real.sqrt (previousScale K ε x) ≤ nextTolerance K ε x / 36 at h
  linarith

/-- The backwards parameter choice with all inequalities used by the sparse
    cut, walk and projected-block arguments. -/
structure BlockLadder (K : ℝ) (ε : ℝ → ℕ → ℝ) where
  scale : ℕ → ℝ
  monotone : Monotone scale
  pos : ∀ j, 0 < scale j
  small : ∀ j, scale j < 1 / 1000000
  gap : ∀ j, scale j < 1 / K - 1 / 6
  backwards : ∀ j < 20,
    let t := scale (j + 1)
    let h := 18 * Real.sqrt (scale j)
    h < t / 8 ∧ h < ε (blockWalkCoefficient t) (blockWalkLength t) ∧ h < 1 / 100 ∧
    h < (1 / K - 1 / ((⌊K⌋₊ : ℝ) + 1)) / 2 ∧ h < (1 / K - 1 / 6) / 2

theorem exists_blockLadder {K : ℝ} (hK : 1 < K) (hK' : K < 6)
    (ε : ℝ → ℕ → ℝ) (hε : ∀ b L, 0 < b → b ≤ 1 → Odd L → 3 ≤ L → 0 < ε b L) :
    Nonempty (BlockLadder K ε) := by
  let prev := previousScale K ε
  let last := upperScale K / 2
  let t (j : ℕ) := (prev^[20 - j]) last
  have hKpos : 0 < K := by linarith
  have hgap := sub_pos.mpr (one_div_lt_one_div_of_lt hKpos hK')
  have hupper : 0 < upperScale K := lt_min (by norm_num) hgap
  have hupper' : upperScale K ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hs (k : ℕ) : 0 < (prev^[k]) last ∧ (prev^[k]) last < upperScale K := by
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      constructor <;> dsimp [last] <;> linarith
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h₀, h₁, _⟩ := previousScale_spec hK hK' hε ih.1 (ih.2.le.trans hupper')
      exact ⟨h₀, h₁.trans ih.2⟩
  have hprev (j : ℕ) (hj : j < 20) : t j = prev (t (j + 1)) := by
    unfold t
    rw [show 20 - j = 20 - (j + 1) + 1 by omega, Function.iterate_succ_apply']
  have hmono : Monotone t := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hj : j < 20
    · rw [hprev j hj]
      have hp := hs (20 - (j + 1))
      exact (previousScale_spec hK hK' hε hp.1 (hp.2.le.trans hupper')).2.1.le
    · unfold t
      rw [show 20 - j = 0 by omega, show 20 - (j + 1) = 0 by omega]
  refine ⟨⟨t, hmono, fun j => (hs _).1, fun j => (hs (20 - j)).2.trans_le (min_le_left _ _),
    fun j => (hs (20 - j)).2.trans_le (min_le_right _ _), ?_⟩⟩
  intro j hj
  dsimp only
  rw [hprev j hj]
  have hp := hs (20 - (j + 1))
  have H := (previousScale_spec hK hK' hε hp.1 (hp.2.le.trans hupper')).2.2
  unfold nextTolerance at H
  simpa only [lt_min_iff] using H

end Stiebitz.CoverPartition
