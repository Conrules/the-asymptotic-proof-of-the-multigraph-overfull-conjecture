import StiebitzOverfull.RegularizationCounting
import StiebitzOverfull.WeightedWalks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalised weighted bipartite double cover from Appendix A.1. -/

open Finset
open scoped BigOperators

namespace Stiebitz

/-- A symmetric, loopless real weight on pairs, with each individual weight in `[0,1]`. -/
structure UnitWeight (X : Type) where
  weight : X → X → ℝ
  symm : ∀ x y, weight x y = weight y x
  loopless : ∀ x, weight x x = 0
  nonneg : ∀ x y, 0 ≤ weight x y
  at_most_one : ∀ x y, weight x y ≤ 1

abbrev DoubleVertex (V : Type) := Bool × V

/-- Exchange the two copies in the bipartite double cover. -/
def coverFlip {V : Type} : DoubleVertex V ≃ DoubleVertex V where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

namespace UnitWeight

variable {X : Type} (w : UnitWeight X)

def degreeInto (A : Finset X) (v : X) : ℝ := ∑ u ∈ A, w.weight v u

def between (A B : Finset X) : ℝ := ∑ v ∈ A, w.degreeInto B v

theorem between_symm (A B : Finset X) : w.between A B = w.between B A := by
  unfold between degreeInto
  rw [Finset.sum_comm]
  simp only [w.symm]

theorem degreeInto_nonneg (A : Finset X) (x : X) : 0 ≤ w.degreeInto A x :=
  Finset.sum_nonneg fun v _ => w.nonneg x v

theorem degreeInto_le_card (A : Finset X) (x : X) : w.degreeInto A x ≤ A.card := by
  unfold degreeInto
  calc
    _ ≤ ∑ _v ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun v _ => w.at_most_one x v)
    _ = _ := by simp

theorem degreeInto_mono {A B : Finset X} (h : A ⊆ B) (v : X) :
    w.degreeInto A v ≤ w.degreeInto B v :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun u _ _ => w.nonneg v u)

theorem degreeInto_union [DecidableEq X] {A B : Finset X} (h : Disjoint A B) (v : X) :
    w.degreeInto (A ∪ B) v = w.degreeInto A v + w.degreeInto B v := Finset.sum_union h

variable [Fintype X]

def degree (x : X) : ℝ := w.degreeInto univ x

end UnitWeight

namespace Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

/-- In opposite sides the pair weight is its multiplicity divided by the common bound. -/
noncomputable def doubleCover {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ) : UnitWeight (DoubleVertex V) where
  weight x y := if x.1 = y.1 then 0 else (G.multiplicity x.2 y.2 : ℝ) / μ
  symm x y := by
    by_cases h : x.1 = y.1
    · simp [h]
    · simp [h, Ne.symm h, G.multiplicity_comm x.2 y.2]
  loopless x := if_pos rfl
  nonneg x y := by split; exact le_rfl; positivity
  at_most_one x y := by
    split
    · norm_num
    · rw [div_le_one (by exact_mod_cast hμ)]
      exact_mod_cast (G.multiplicity_le_maxMultiplicity x.2 y.2).trans hcap

theorem doubleCover_flip {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (x y : DoubleVertex V) : (G.doubleCover hμ hcap).weight (coverFlip x) (coverFlip y) =
      (G.doubleCover hμ hcap).weight x y := by
  cases x with
  | mk a u => cases y with | mk b v => cases a <;> cases b <;> rfl

theorem doubleCover_degree {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (x : DoubleVertex V) : (G.doubleCover hμ hcap).degree x = (G.degree x.2 : ℝ) / μ := by
  obtain ⟨s, u⟩ := x
  unfold UnitWeight.degree UnitWeight.degreeInto
  rw [Fintype.sum_prod_type]
  cases s <;>
    simp only [Fintype.sum_bool, doubleCover, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero] <;>
    simp_rw [div_eq_mul_inv] <;>
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← G.degree_eq_sum_multiplicity]

theorem doubleCover_degree_le {q μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (hdeg : G.maxDegree ≤ q) (x : DoubleVertex V) :
    (G.doubleCover hμ hcap).degree x ≤ (q : ℝ) / μ := by
  rw [G.doubleCover_degree]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (G.degree_le_maxDegree x.2).trans hdeg)
    (Nat.cast_nonneg μ)

theorem doubleCover_total_deficit {q μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ) :
    (∑ x : DoubleVertex V, ((q : ℝ) / μ - (G.doubleCover hμ hcap).degree x)) =
      2 * ∑ v : V, (((q : ℝ) - G.degree v) / μ) := by
  simp_rw [G.doubleCover_degree, ← sub_div]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]

end Multigraph

end Stiebitz
