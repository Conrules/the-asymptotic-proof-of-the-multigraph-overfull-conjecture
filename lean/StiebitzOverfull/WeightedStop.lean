import StiebitzOverfull.WeightedRefinementWeights

/-! The finite refinement process stops before twenty steps. -/

open Finset
open scoped BigOperators

namespace Stiebitz.CoverPartition

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A cover partition is invariant under its involution as a relation on vertices. -/
def Symmetric (σ : X → X) (f : X → ℕ) : Prop := ∀ x y, f x = f y ↔ f (σ x) = f (σ y)

/-- A cell has no sparse cut with at least `n/40` vertices on each side. -/
def AllCutsLarge (w : UnitWeight X) (n : ℕ) (τ : ℝ) (f : X → ℕ) : Prop :=
  ∀ i (A : Finset X), A ⊆ cell f i → n ≤ 40 * A.card → n ≤ 40 * (cell f i \ A).card →
    τ * (n : ℝ)^2 ≤ w.between A (cell f i \ A)

private theorem exists_small_cut (w : UnitWeight X) (n : ℕ) (τ : ℝ) (f : X → ℕ)
    (h : ¬AllCutsLarge w n τ f) :
    ∃ (i : ℕ) (A : Finset X), A ⊆ cell f i ∧ n ≤ 40 * A.card ∧ n ≤ 40 * (cell f i \ A).card ∧
      w.between A (cell f i \ A) < τ * (n : ℝ)^2 := by
  unfold AllCutsLarge at h
  push Not at h
  exact h

omit [DecidableEq X] in
theorem totalDeficit_start (w : UnitWeight X) (D : ℝ) :
    totalDeficit w (fun _ => 0) D = ∑ z, (D - w.degree z) := by
  simp [totalDeficit, internalDegree, cell, UnitWeight.degree]

private theorem refine_budget {n j : ℕ} {tj tnext old new cross : ℝ} (hmono : tj ≤ tnext)
    (hold : old ≤ (1 + 4 * (j : ℝ)) * tj * (n : ℝ)^2)
    (hcross : cross ≤ tnext * (n : ℝ)^2) (hnew : new ≤ old + 4 * cross) :
    new ≤ (1 + 4 * ((j + 1 : ℕ) : ℝ)) * tnext * (n : ℝ)^2 := by
  have hcoeff : (0 : ℝ) ≤ 1 + 4 * (j : ℝ) := by positivity
  have hj := mul_le_mul_of_nonneg_left hmono hcoeff
  have hj' := mul_le_mul_of_nonneg_right hj (sq_nonneg (n : ℝ))
  push_cast
  nlinarith only [hj', hold, hcross, hnew]

private theorem budget_le_small {n j : ℕ} {t budget : ℝ} (hj : j ≤ 20)
    (ht : t ≤ 1 / 1000000) (h : budget ≤ (1 + 4 * (j : ℝ)) * t * (n : ℝ)^2) :
    budget ≤ (n : ℝ)^2 / 1000 := by
  have hcoeff : (0 : ℝ) ≤ 1 + 4 * (j : ℝ) := by positivity
  have hj' : (j : ℝ) ≤ 20 := by exact_mod_cast hj
  have hm := mul_le_mul_of_nonneg_left ht hcoeff
  have hcomp : (1 + 4 * (j : ℝ)) * t ≤ 1 / 1000 := by linarith
  have hm' := mul_le_mul_of_nonneg_right hcomp (sq_nonneg (n : ℝ))
  linarith

/-- At most nineteen simultaneous refinements are needed before the cells have
    no sparse cut with both sides of size at least `n/40`. -/
theorem exists_stable_partition (w : UnitWeight X) (σ : X → X)
    (hσ : Function.Involutive σ) {n : ℕ} {D : ℝ} (hn : 0 < n) (hX : Fintype.card X = 2 * n)
    (hD : (n : ℝ) / 6 ≤ D) (hmax : ∀ z, w.degree z ≤ D) (t : ℕ → ℝ) (ht : Monotone t)
    (htiny : ∀ j ≤ 20, t j ≤ 1 / 1000000)
    (hinitial : ∑ z : X, (D - w.degree z) ≤ t 0 * (n : ℝ)^2)
    (hw : ∀ x y, w.weight (σ x) (σ y) = w.weight x y) :
    ∃ j < 20, ∃ f : X → ℕ, Symmetric σ f ∧ AllCutsLarge w n (t (j + 1)) f ∧
      totalDeficit w f D ≤ (1 + 4 * (j : ℝ)) * t j * (n : ℝ)^2 := by
  classical
  by_contra hno
  have hex : ∀ j ≤ 20, ∃ f : X → ℕ, Symmetric σ f ∧ j ≤ (largeLabels f n).card ∧
      totalDeficit w f D ≤ (1 + 4 * (j : ℝ)) * t j * (n : ℝ)^2 := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨fun _ => 0, fun _ _ => Iff.rfl, Nat.zero_le _, ?_⟩
        rw [totalDeficit_start]
        simpa using hinitial
    | succ j ih =>
        intro hj
        obtain ⟨f, hf, hrank, hbudget⟩ := ih (by omega)
        have hbad : ¬AllCutsLarge w n (t (j + 1)) f :=
          fun hgood => hno ⟨j, by omega, f, hf, hgood, hbudget⟩
        obtain ⟨i, A, hA, hl, hr, hcut⟩ := exists_small_cut w n (t (j + 1)) f hbad
        let g := refineLabels f A σ
        have hnew := totalDeficit_refine_le w f i A hA σ hσ hf hw D
        have hg : totalDeficit w g D ≤ (1 + 4 * ((j + 1 : ℕ) : ℝ)) * t (j + 1) * (n : ℝ)^2 :=
          refine_budget (ht (Nat.le_succ j)) hbudget hcut.le hnew
        have hsmaller := budget_le_small hj (htiny _ hj) hg
        have hs := smallVertices_card_bound w g hn hD hmax hsmaller
        have hincr := card_largeLabels_strict_refine f n i A σ hA hl hr hs
        exact ⟨g, refineLabels_stable f A σ hσ hf, Nat.lt_of_le_of_lt hrank hincr, hg⟩
  obtain ⟨f, _, h⟩ := hex 20 (by decide)
  exact (card_largeLabels_lt_twenty f hX).not_ge h.1

end Stiebitz.CoverPartition
