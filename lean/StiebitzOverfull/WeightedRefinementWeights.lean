import StiebitzOverfull.WeightedRefinement
import Mathlib.Tactic.Ring

/-! Weight costs of symmetric refinements and removing exceptional vertices. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.CoverPartition

variable {X : Type} [Fintype X] [DecidableEq X]

def internalDegree (w : UnitWeight X) (f : X → ℕ) (x : X) : ℝ :=
  w.degreeInto (cell f (f x)) x

def totalDeficit (w : UnitWeight X) (f : X → ℕ) (D : ℝ) : ℝ :=
  ∑ x : X, (D - internalDegree w f x)

omit [DecidableEq X] in
private theorem internalDegree_eq_sum (w : UnitWeight X) (f : X → ℕ) (x : X) :
    internalDegree w f x = ∑ y : X, if f x = f y then w.weight x y else 0 := by
  rw [internalDegree, UnitWeight.degreeInto, cell, Finset.sum_filter]
  simp only [eq_comm]

omit [DecidableEq X] in
private theorem deficit_difference (w : UnitWeight X) {f g : X → ℕ}
    (hfg : ∀ x y, g x = g y → f x = f y) (D : ℝ) :
    totalDeficit w g D - totalDeficit w f D =
      ∑ x : X, ∑ y : X, if f x = f y ∧ g x ≠ g y then w.weight x y else 0 := by
  rw [totalDeficit, totalDeficit, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have h : (D - internalDegree w g x) - (D - internalDegree w f x) =
      internalDegree w f x - internalDegree w g x := by ring
  rw [h, internalDegree_eq_sum w f x, internalDegree_eq_sum w g x, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hg : g x = g y
  · simp [hg, hfg x y hg]
  · by_cases hf : f x = f y <;> simp [hg, hf]

private def crosses (A : Finset X) (x y : X) : Prop := ¬ (x ∈ A ↔ y ∈ A)

private noncomputable def splitTerm (w : UnitWeight X) (f : X → ℕ) (A : Finset X) (x y : X) : ℝ :=
  if f x = f y ∧ crosses A x y then w.weight x y else 0

private theorem term_of_cut (w : UnitWeight X) (f : X → ℕ) (i : ℕ) (A : Finset X)
    (hA : A ⊆ cell f i) (x y : X) :
    splitTerm w f A x y =
      (if x ∈ A ∧ y ∈ cell f i \ A then w.weight x y else 0) +
      (if x ∈ cell f i \ A ∧ y ∈ A then w.weight x y else 0) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [splitTerm, crosses, hx, hy]
  · have hfx := mem_cell.mp (hA hx)
    simp [splitTerm, crosses, hx, hy, hfx, eq_comm]
  · have hfy := mem_cell.mp (hA hy)
    simp [splitTerm, crosses, hx, hy, hfy]
  · simp [splitTerm, crosses, hx, hy]

private theorem between_eq_sum (w : UnitWeight X) (A B : Finset X) :
    (∑ x : X, ∑ y : X, if x ∈ A ∧ y ∈ B then w.weight x y else 0) = w.between A B := by
  have h (x : X) : (∑ y : X, if x ∈ A ∧ y ∈ B then w.weight x y else 0) =
      if x ∈ A then w.degreeInto B x else 0 := by
    by_cases hx : x ∈ A
    · simp only [hx, true_and, if_true, UnitWeight.degreeInto]
      rw [← Finset.sum_filter]
      simp
    · simp [hx]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp [UnitWeight.between]

private theorem splitTerm_sum (w : UnitWeight X) (f : X → ℕ) (i : ℕ) (A : Finset X)
    (hA : A ⊆ cell f i) :
    (∑ x : X, ∑ y : X, splitTerm w f A x y) = 2 * w.between A (cell f i \ A) := by
  simp_rw [term_of_cut w f i A hA, Finset.sum_add_distrib, between_eq_sum]
  rw [w.between_symm (cell f i \ A) A, two_mul]

omit [Fintype X] in
private theorem loss_term_le (w : UnitWeight X) (f : X → ℕ) (A : Finset X) (σ : X → X)
    (x y : X) :
    (if f x = f y ∧ refineLabels f A σ x ≠ refineLabels f A σ y then w.weight x y else 0) ≤
      splitTerm w f A x y +
      (if f x = f y ∧ crosses A (σ x) (σ y) then w.weight x y else 0) := by
  by_cases hf : f x = f y
  · by_cases h1 : x ∈ A ↔ y ∈ A <;> by_cases h2 : σ x ∈ A ↔ σ y ∈ A
    · have h := (refineLabels_eq_iff f A σ x y).mpr ⟨hf,h1,h2⟩
      simp [hf, h, h1, h2, splitTerm, crosses]
    · have h : refineLabels f A σ x ≠ refineLabels f A σ y :=
        fun h => h2 ((refineLabels_eq_iff f A σ x y).mp h).2.2
      simp [hf, h, h1, h2, splitTerm, crosses]
    · have h : refineLabels f A σ x ≠ refineLabels f A σ y :=
        fun h => h1 ((refineLabels_eq_iff f A σ x y).mp h).2.1
      simp [hf, h, h1, h2, splitTerm, crosses]
    · have h : refineLabels f A σ x ≠ refineLabels f A σ y :=
        fun h => h1 ((refineLabels_eq_iff f A σ x y).mp h).2.1
      have hw := w.nonneg x y
      simp [hf, h, h1, h2, splitTerm, crosses, hw]
  · simp [hf, splitTerm]

/-- Refining along a shore and its image adds at most four times that shore's cut
    weight to the total internal deficit. The common refinement can be in one cell. -/
theorem totalDeficit_refine_le (w : UnitWeight X) (f : X → ℕ) (i : ℕ) (A : Finset X)
    (hA : A ⊆ cell f i) (σ : X → X) (hσ : Function.Involutive σ)
    (hf : ∀ x y, f x = f y ↔ f (σ x) = f (σ y))
    (hw : ∀ x y, w.weight (σ x) (σ y) = w.weight x y) (D : ℝ) :
    totalDeficit w (refineLabels f A σ) D ≤
      totalDeficit w f D + 4 * w.between A (cell f i \ A) := by
  have hfg (x y : X) (hxy : refineLabels f A σ x = refineLabels f A σ y) : f x = f y :=
    ((refineLabels_eq_iff f A σ x y).mp hxy).1
  have hd := deficit_difference w hfg D
  have hb : (∑ x : X, ∑ y : X,
      if f x = f y ∧ refineLabels f A σ x ≠ refineLabels f A σ y then w.weight x y else 0) ≤
      ∑ x : X, ∑ y : X, (splitTerm w f A x y +
        (if f x = f y ∧ crosses A (σ x) (σ y) then w.weight x y else 0)) :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => loss_term_le w f A σ x y))
  have hr (x y : X) :
      (if f x = f y ∧ crosses A (σ x) (σ y) then w.weight x y else 0) =
        splitTerm w f A (σ x) (σ y) := by
    simp only [splitTerm, ← hf x y, hw x y]
  have hsum : (∑ x : X, ∑ y : X, splitTerm w f A (σ x) (σ y)) =
      ∑ x : X, ∑ y : X, splitTerm w f A x y := by
    let e : X ≃ X := ⟨σ, σ, hσ, hσ⟩
    calc
      _ = ∑ x : X, ∑ y : X, splitTerm w f A (σ x) y := by
        apply Finset.sum_congr rfl
        intro x _
        exact Equiv.sum_comp e (splitTerm w f A (σ x))
      _ = _ := Equiv.sum_comp e (fun x => ∑ y : X, splitTerm w f A x y)
  simp_rw [hr, Finset.sum_add_distrib] at hb
  rw [hsum, splitTerm_sum w f i A hA, ← hd] at hb
  linarith

end Stiebitz.CoverPartition

namespace Stiebitz.UnitWeight

variable {X : Type} [DecidableEq X] (w : UnitWeight X)

/-- At most one unit of weighted degree is lost per removed vertex. -/
theorem degreeInto_sdiff_loss (A B : Finset X) (v : X) :
    w.degreeInto A v ≤ w.degreeInto (A \ B) v + B.card := by
  have hpart : A \ B ∪ A ∩ B = A := by
    ext x
    simp
    tauto
  have hdis : Disjoint (A \ B) (A ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have hcard : ((A ∩ B).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : A ∩ B ⊆ B)
  calc
    _ = w.degreeInto (A \ B ∪ A ∩ B) v := congrArg (fun S => w.degreeInto S v) hpart.symm
    _ = w.degreeInto (A \ B) v + w.degreeInto (A ∩ B) v := w.degreeInto_union hdis v
    _ ≤ _ := add_le_add le_rfl ((w.degreeInto_le_card (A ∩ B) v).trans hcard)

/-- Extending a cut by putting all removed vertices on one side costs at most the
    product of the other shore size and the number of added vertices. -/
theorem between_union_loss (A B R : Finset X) (h : Disjoint B R) :
    w.between A (B ∪ R) ≤ w.between A B + (A.card : ℝ) * R.card := by
  unfold between
  simp_rw [w.degreeInto_union h, Finset.sum_add_distrib]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _x ∈ A, (R.card : ℝ) := Finset.sum_le_sum (fun x _ => w.degreeInto_le_card R x)
    _ = _ := by simp

end Stiebitz.UnitWeight

namespace Stiebitz.CoverPartition

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Vertices whose deficit is too large for the surviving-cell degree bound. -/
noncomputable def badVertices (w : UnitWeight X) (f : X → ℕ) (D p : ℝ) : Finset X :=
  univ.filter (fun x => p < D - internalDegree w f x)

omit [DecidableEq X] in
@[simp] theorem mem_badVertices (w : UnitWeight X) (f : X → ℕ) (D p : ℝ) (x : X) :
    x ∈ badVertices w f D p ↔ p < D - internalDegree w f x := by
  simp [badVertices]

omit [DecidableEq X] in
/-- The deficit budget bounds the number of bad vertices. -/
theorem card_badVertices_le (w : UnitWeight X) (f : X → ℕ) {D p L : ℝ}
    (hp : 0 < p) (hdeg : ∀ x, internalDegree w f x ≤ D)
    (htotal : totalDeficit w f D ≤ p * L) :
    ((badVertices w f D p).card : ℝ) ≤ L := by
  have h : p * ((badVertices w f D p).card : ℝ) ≤ totalDeficit w f D := by
    calc
      _ = ∑ x ∈ badVertices w f D p, p := by simp [mul_comm]
      _ ≤ ∑ x ∈ badVertices w f D p, (D - internalDegree w f x) :=
        Finset.sum_le_sum (fun x hx => ((mem_badVertices w f D p x).mp hx).le)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => sub_nonneg.mpr (hdeg x))
  exact le_of_mul_le_mul_left (h.trans htotal) hp

omit [DecidableEq X] in
/-- Internal degrees are invariant under a weight-preserving involution that maps cells
    to cells. -/
theorem internalDegree_involution (w : UnitWeight X) (f : X → ℕ) (σ : X → X)
    (hσ : Function.Involutive σ) (hf : ∀ x y, f x = f y ↔ f (σ x) = f (σ y))
    (hw : ∀ x y, w.weight (σ x) (σ y) = w.weight x y) (x : X) :
    internalDegree w f (σ x) = internalDegree w f x := by
  let e : X ≃ X := ⟨σ, σ, hσ, hσ⟩
  rw [internalDegree_eq_sum, internalDegree_eq_sum]
  calc
    _ = ∑ y : X, if f (σ x) = f (σ y) then w.weight (σ x) (σ y) else 0 :=
      (Equiv.sum_comp e (fun y => if f (σ x) = f y then w.weight (σ x) y else 0)).symm
    _ = _ := by simp only [← hf x _, hw x _]

omit [DecidableEq X] in
theorem badVertices_involution (w : UnitWeight X) (f : X → ℕ) (σ : X → X)
    (hσ : Function.Involutive σ) (hf : ∀ x y, f x = f y ↔ f (σ x) = f (σ y))
    (hw : ∀ x y, w.weight (σ x) (σ y) = w.weight x y) (D p : ℝ) (x : X) :
    σ x ∈ badVertices w f D p ↔ x ∈ badVertices w f D p := by
  rw [mem_badVertices, mem_badVertices, internalDegree_involution w f σ hσ hf hw]

/-- A surviving vertex loses at most the number of removed vertices from its old
    cell degree, in addition to its own deficit. -/
theorem degree_into_surviving_cell (w : UnitWeight X) (f : X → ℕ) {D p : ℝ}
    (hbad : ((badVertices w f D p).card : ℝ) ≤ p)
    {x : X} (hx : x ∉ badVertices w f D p) :
    D - 2 * p ≤ w.degreeInto (cell f (f x) \ badVertices w f D p) x := by
  have hx' : D - internalDegree w f x ≤ p := le_of_not_gt
    (fun h => hx ((mem_badVertices w f D p x).mpr h))
  have h := w.degreeInto_sdiff_loss (cell f (f x)) (badVertices w f D p) x
  change internalDegree w f x ≤ _ at h
  linarith

omit [DecidableEq X] in
theorem subset_badVertices_of_small_cell (w : UnitWeight X) (f : X → ℕ) (i : ℕ)
    {D p : ℝ} (hsmall : ((cell f i).card : ℝ) < D - p) :
    cell f i ⊆ badVertices w f D p := by
  intro x hx
  have h : internalDegree w f x ≤ ((cell f i).card : ℝ) := by
    rw [internalDegree, mem_cell.mp hx]
    exact w.degreeInto_le_card (cell f i) x
  exact (mem_badVertices w f D p x).mpr (by linarith)

end Stiebitz.CoverPartition

namespace Stiebitz.UnitWeight

variable {X : Type} [DecidableEq X] (w : UnitWeight X)

/-- After removing at most p vertices from a cell of size at most 2n, each
    macroscopic cut loses at most pn from the stopping-rule lower bound. -/
theorem between_surviving_cut_ge (C R A B : Finset X) (n : ℕ) (L p : ℝ)
    (hsize : C.card ≤ 2 * n) (hremoved : (R.card : ℝ) ≤ p)
    (hpart : A ∪ B = C \ R) (hdis : Disjoint A B)
    (hleft : n ≤ 40 * A.card) (hright : n ≤ 40 * B.card)
    (hstop : ∀ S ⊆ C, n ≤ 40 * S.card → n ≤ 40 * (C \ S).card → L ≤ w.between S (C \ S)) :
    L - p * n ≤ w.between A B := by
  have auxiliary (S T : Finset X) (hST : S ∪ T = C \ R) (hDT : Disjoint S T)
      (hS : n ≤ 40 * S.card) (hT : n ≤ 40 * T.card) (hSN : S.card ≤ n) :
      L - p * n ≤ w.between S T := by
    have hall (x : X) : (x ∈ S ∨ x ∈ T) ↔ x ∈ C ∧ x ∉ R := by
      simpa only [Finset.mem_union, Finset.mem_sdiff] using
        Iff.of_eq (congrArg (fun U : Finset X => x ∈ U) hST)
    have hSC : S ⊆ C := fun x hx => ((hall x).mp (Or.inl hx)).1
    have hB : C \ S = T ∪ (C ∩ R) := by
      ext x
      have hsep : ¬ (x ∈ S ∧ x ∈ T) :=
        fun h => (Finset.disjoint_left.mp hDT) h.1 h.2
      have hx := hall x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
    have hTR : Disjoint T (C ∩ R) := by
      apply Finset.disjoint_left.mpr
      intro x hx ht
      exact ((hall x).mp (Or.inr hx)).2 ((Finset.mem_inter.mp ht).2)
    have hcard : T.card ≤ (C \ S).card := by
      rw [hB]
      exact Finset.card_le_card Finset.subset_union_left
    have hs := hstop S hSC hS (by omega)
    rw [hB] at hs
    have hb := w.between_union_loss S T (C ∩ R) hTR
    have he : ((C ∩ R).card : ℝ) ≤ p := le_trans
      (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : C ∩ R ⊆ R)) hremoved
    have hp : 0 ≤ p := (Nat.cast_nonneg _).trans hremoved
    have hf : (S.card : ℝ) * ((C ∩ R).card : ℝ) ≤ p * n := by
      calc
        _ ≤ (n : ℝ) * p :=
          mul_le_mul (by exact_mod_cast hSN) he (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = _ := mul_comm _ _
    linarith
  have hcard : A.card + B.card ≤ C.card := by
    rw [← Finset.card_union_of_disjoint hdis, hpart]
    exact Finset.card_le_card (Finset.sdiff_subset)
  by_cases hA : A.card ≤ n
  · exact auxiliary A B hpart hdis hleft hright hA
  · rw [w.between_symm A B]
    exact auxiliary B A (by rwa [Finset.union_comm]) hdis.symm hright hleft (by omega)

end Stiebitz.UnitWeight

