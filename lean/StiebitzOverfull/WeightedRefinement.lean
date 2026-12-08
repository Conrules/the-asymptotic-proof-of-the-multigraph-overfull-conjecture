import StiebitzOverfull.WeightedCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Symmetric refinements of the cover cells and the bounded stopping argument. -/

open Finset
open scoped BigOperators

namespace Stiebitz.CoverPartition

variable {X : Type} [Fintype X] [DecidableEq X]

def cell (f : X → ℕ) (i : ℕ) : Finset X := univ.filter fun x => f x = i

omit [DecidableEq X] in
@[simp] theorem mem_cell {f : X → ℕ} {i : ℕ} {x : X} : x ∈ cell f i ↔ f x = i := by
  simp [cell]

def labels (f : X → ℕ) : Finset ℕ := univ.image f

omit [DecidableEq X] in
theorem mem_labels (f : X → ℕ) (x : X) : f x ∈ labels f := Finset.mem_image_of_mem f (mem_univ x)

def largeLabels (f : X → ℕ) (n : ℕ) : Finset ℕ := (labels f).filter fun i => n < 10 * (cell f i).card

def smallVertices (f : X → ℕ) (n : ℕ) : Finset X :=
  univ.filter fun x => f x ∉ largeLabels f n

private def flag (A : Finset X) (x : X) : ℕ := if x ∈ A then 1 else 0

omit [Fintype X] in
private theorem flag_le (A : Finset X) (x : X) : flag A x ≤ 1 := by
  unfold flag
  split <;> omega

omit [Fintype X] in
private theorem flag_eq_iff (A : Finset X) (x y : X) : flag A x = flag A y ↔ (x ∈ A ↔ y ∈ A) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [flag, hx, hy]

/-- Refine simultaneously along a set and its image under the cover involution. -/
def refineLabels (f : X → ℕ) (A : Finset X) (σ : X → X) (x : X) : ℕ :=
  4 * f x + 2 * flag A x + flag A (σ x)

omit [Fintype X] in
theorem refineLabels_parent (f : X → ℕ) (A : Finset X) (σ : X → X) (x : X) :
    refineLabels f A σ x / 4 = f x := by
  have := flag_le A x
  have := flag_le A (σ x)
  unfold refineLabels
  omega

omit [Fintype X] in
theorem refineLabels_eq_iff (f : X → ℕ) (A : Finset X) (σ : X → X) (x y : X) :
    refineLabels f A σ x = refineLabels f A σ y ↔
      f x = f y ∧ (x ∈ A ↔ y ∈ A) ∧ (σ x ∈ A ↔ σ y ∈ A) := by
  rw [← flag_eq_iff, ← flag_eq_iff]
  have h₁ := flag_le A x
  have h₂ := flag_le A y
  have h₃ := flag_le A (σ x)
  have h₄ := flag_le A (σ y)
  unfold refineLabels
  omega

omit [Fintype X] in
theorem refineLabels_stable (f : X → ℕ) (A : Finset X) (σ : X → X) (hσ : Function.Involutive σ)
    (hstable : ∀ x y, f x = f y ↔ f (σ x) = f (σ y)) (x y : X) :
    refineLabels f A σ x = refineLabels f A σ y ↔
      refineLabels f A σ (σ x) = refineLabels f A σ (σ y) := by
  rw [refineLabels_eq_iff, refineLabels_eq_iff, hσ, hσ, ← hstable x y]
  tauto

theorem refinedCell_subcell (f : X → ℕ) (A : Finset X) (σ : X → X) (i : ℕ) :
    cell (refineLabels f A σ) i ⊆ cell f (i / 4) := by
  intro x hx
  have h := mem_cell.mp hx
  exact mem_cell.mpr ((refineLabels_parent f A σ x).symm.trans (congrArg (· / 4) h))

omit [DecidableEq X] in
theorem sum_card_cell (f : X → ℕ) : ∑ i ∈ labels f, (cell f i).card = Fintype.card X := by
  simpa only [labels, cell, Finset.card_univ] using
    (Finset.card_eq_sum_card_image f (Finset.univ : Finset X)).symm

omit [DecidableEq X] in
theorem card_largeLabels_lt_twenty (f : X → ℕ) {n : ℕ}
    (hX : Fintype.card X = 2 * n) : (largeLabels f n).card < 20 := by
  by_cases he : (largeLabels f n).Nonempty
  · have hs (i : ℕ) (hi : i ∈ largeLabels f n) : n < 10 * (cell f i).card :=
      (Finset.mem_filter.mp hi).2
    have hlt : ∑ _i ∈ largeLabels f n, n < ∑ i ∈ largeLabels f n, 10 * (cell f i).card := by
      obtain ⟨i, hi⟩ := he
      exact Finset.sum_lt_sum (fun j hj => (hs j hj).le) ⟨i, hi, hs i hi⟩
    have hsum : (∑ i ∈ largeLabels f n, (cell f i).card) ≤ Fintype.card X := by
      rw [← sum_card_cell f]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hlt
    have hc : (largeLabels f n).card * n < 20 * n := by
      refine hlt.trans_le ?_
      rw [hX] at hsum
      calc
        _ ≤ 10 * (2 * n) := Nat.mul_le_mul_left _ hsum
        _ = _ := by omega
    exact Nat.lt_of_mul_lt_mul_right hc
  · have hh := Finset.not_nonempty_iff_eq_empty.mp he
    rw [hh, Finset.card_empty]
    decide

omit [DecidableEq X] in
/-- If fewer than `n/40` vertices lie in small new cells, any set of size at least
    `n/40` meets a large new cell. -/
theorem exists_large_label_of_card (f : X → ℕ) (n : ℕ) (A : Finset X)
    (hs : 40 * (smallVertices f n).card < n) (hA : n ≤ 40 * A.card) :
    ∃ x ∈ A, f x ∈ largeLabels f n := by
  have hnot : ¬ A ⊆ smallVertices f n := by
    intro hsub
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx, hnx⟩ := Finset.not_subset.mp hnot
  exact ⟨x, hx, by simpa [smallVertices] using hnx⟩

/-- A split of a cell into two shores of size at least `n/40` strictly increases
    the number of large cells, provided the refined cells have few small vertices. -/
theorem card_largeLabels_strict_refine (f : X → ℕ) (n i : ℕ) (A : Finset X) (σ : X → X)
    (hA : A ⊆ cell f i)
    (hleft : n ≤ 40 * A.card) (hright : n ≤ 40 * (cell f i \ A).card)
    (hsmall : 40 * (smallVertices (refineLabels f A σ) n).card < n) :
    (largeLabels f n).card < (largeLabels (refineLabels f A σ) n).card := by
  let g := refineLabels f A σ
  let O := largeLabels f n
  let N := largeLabels g n
  have himage : N.image (· / 4) = O := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hkl, hks⟩ := Finset.mem_filter.mp hk
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hkl
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨x, mem_univ _, (refineLabels_parent f A σ x).symm.trans (congrArg (· / 4) hx)⟩
      · have hc := Finset.card_le_card (refinedCell_subcell f A σ k)
        change n < 10 * (cell (refineLabels f A σ) k).card at hks
        omega
    · intro hj
      have hsize := (Finset.mem_filter.mp hj).2
      obtain ⟨x, hx, hxlarge⟩ := exists_large_label_of_card g n (cell f j) hsmall (by omega)
      exact Finset.mem_image.mpr ⟨g x, hxlarge, (refineLabels_parent f A σ x).trans (mem_cell.mp hx)⟩
  obtain ⟨x, hx, hxlarge⟩ := exists_large_label_of_card g n A hsmall hleft
  obtain ⟨y, hy, hylarge⟩ := exists_large_label_of_card g n (cell f i \ A) hsmall hright
  have hxy : g x ≠ g y := fun h => (Finset.mem_sdiff.mp hy).2
    (((refineLabels_eq_iff f A σ x y).mp h).2.1.mp hx)
  have hparent : g x / 4 = g y / 4 := by
    rw [refineLabels_parent f A σ x, refineLabels_parent f A σ y]
    exact (mem_cell.mp (hA hx)).trans (mem_cell.mp (Finset.mem_sdiff.mp hy).1).symm
  have hnoinj : ¬ Set.InjOn (fun j : ℕ => j / 4) (N : Set ℕ) :=
    fun h => hxy (h hxlarge hylarge hparent)
  have hm := Finset.card_image_le (s := N) (f := fun j : ℕ => j / 4)
  have hne : (N.image (· / 4)).card ≠ N.card := fun h => hnoinj (Finset.card_image_iff.mp h)
  change O.card < N.card
  rw [← himage]
  omega

omit [DecidableEq X] in
/-- The small cells contain fewer than `n/40` vertices whenever the total
    internal deficit is at most `n²/1000`. -/
theorem smallVertices_card_bound (w : UnitWeight X) (f : X → ℕ) {n : ℕ} {D : ℝ}
    (hn : 0 < n) (hD : (n : ℝ) / 6 ≤ D) (hmax : ∀ v, w.degree v ≤ D)
    (hdef : ∑ v : X, (D - w.degreeInto (cell f (f v)) v) ≤ (n : ℝ)^2 / 1000) :
    40 * (smallVertices f n).card < n := by
  let U := smallVertices f n
  have hlow (v : X) (hv : v ∈ U) : (n : ℝ) / 15 ≤ D - w.degreeInto (cell f (f v)) v := by
    have hc : 10 * (cell f (f v)).card ≤ n := by
      by_contra! h
      have hlarge : f v ∈ largeLabels f n := Finset.mem_filter.mpr ⟨mem_labels f v, h⟩
      exact (Finset.mem_filter.mp hv).2 hlarge
    have hc' : 10 * ((cell f (f v)).card : ℝ) ≤ n := by exact_mod_cast hc
    linarith [w.degreeInto_le_card (cell f (f v)) v]
  have hnon (v : X) : 0 ≤ D - w.degreeInto (cell f (f v)) v :=
    sub_nonneg.mpr ((w.degreeInto_mono (Finset.subset_univ _) v).trans (hmax v))
  have hsum : (n : ℝ) / 15 * (U.card : ℝ) ≤ (n : ℝ)^2 / 1000 := by
    calc
      _ = ∑ _v ∈ U, (n : ℝ) / 15 := by simp [mul_comm]
      _ ≤ ∑ v ∈ U, (D - w.degreeInto (cell f (f v)) v) := Finset.sum_le_sum hlow
      _ ≤ ∑ v : X, (D - w.degreeInto (cell f (f v)) v) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hnon v)
      _ ≤ _ := hdef
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : (n : ℝ) / 15 * (U.card : ℝ) < (n : ℝ) / 15 * ((n : ℝ) / 40) := by
    have hn2 : 0 < (n : ℝ)^2 := sq_pos_of_pos hnr
    nlinarith only [hsum, hn2]
  have hu : (U.card : ℝ) < (n : ℝ) / 40 := lt_of_mul_lt_mul_left hh (by positivity)
  have hr : 40 * (U.card : ℝ) < (n : ℝ) := by linarith
  exact_mod_cast hr

end Stiebitz.CoverPartition
