import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Stiebitz

open Finset
open scoped BigOperators

private theorem zmodTwo_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private def point {A : Type} [DecidableEq A] (x y : A) : ZMod 2 := if x = y then 1 else 0

/-- The violations toggled by switching two colours between two labels. -/
def parityCorner {L C : Type} [DecidableEq L] [DecidableEq C]
    (u v : L) (c d : C) (a : L) (i : C) : ZMod 2 :=
  (point u a + point v a) * (point c i + point d i)

section Corners

variable {L C : Type} [DecidableEq L] [DecidableEq C]

private theorem parityCorner_sameLabel (u : L) (c d : C) (a : L) (i : C) :
    parityCorner u u c d a i = 0 := by
  rw [parityCorner, zmodTwo_add_self, zero_mul]

private theorem parityCorner_sameColour (u v : L) (c : C) (a : L) (i : C) :
    parityCorner u v c c a i = 0 := by
  rw [parityCorner, zmodTwo_add_self, mul_zero]

private theorem parityCorner_join (u v w : L) (c d : C) (a : L) (i : C) :
    parityCorner u v c d a i + parityCorner v w c d a i = parityCorner u w c d a i := by
  rw [parityCorner, parityCorner, parityCorner, ← add_mul]
  congr 1
  calc
    _ = point u a + point w a + (point v a + point v a) := by ring
    _ = _ := by rw [zmodTwo_add_self, add_zero]

variable [Fintype L] [Fintype C]

private theorem sum_point_mul {A : Type} [Fintype A] [DecidableEq A] (g : A → ZMod 2) (a : A) :
    ∑ x, g x * point x a = g a := by
  simp [point, mul_ite]

/-- The matrix of violated label parities can be written as a sum of
two-colour, two-label toggles at fixed root and anchor coordinates. -/
theorem parityCorner_decomposition (m : L → C → ZMod 2) (root : L) (anchor : C)
    (hrows : ∀ a : L, ∑ i : C, m a i = 0) (hcols : ∀ i : C, ∑ a : L, m a i = 0)
    (a : L) (i : C) : ∑ u : L, ∑ c : C, m u c * parityCorner u root c anchor a i = m a i := by
  have column (c : C) : ∑ u : L, m u c * (point u a + point root a) = m a c := by
    simp_rw [mul_add]
    rw [sum_add_distrib, sum_point_mul, ← sum_mul, hcols c, zero_mul, add_zero]
  have row : ∑ c : C, m a c * (point c i + point anchor i) = m a i := by
    simp_rw [mul_add]
    rw [sum_add_distrib, sum_point_mul, ← sum_mul, hrows a, zero_mul, add_zero]
  rw [sum_comm]
  simp_rw [parityCorner, ← mul_assoc, ← sum_mul, column]
  exact row

variable {State : Type} (H : SimpleGraph L) (step : State → State → Prop)
  (bad : State → L → C → ZMod 2)

omit [Fintype L] [Fintype C] in
private theorem switch_along_walk
    (hswitch : ∀ (x : State) {u v : L} {c d : C}, H.Adj u v → c ≠ d →
      ∃ y, step x y ∧ ∀ a i, bad y a i = bad x a i + parityCorner u v c d a i)
    {u v : L} (p : H.Walk u v) {c d : C} (hcd : c ≠ d) (x : State) :
    ∃ y, Relation.ReflTransGen step x y ∧ ∀ a i, bad y a i = bad x a i + parityCorner u v c d a i := by
  induction p generalizing x with
  | nil => exact ⟨x, Relation.ReflTransGen.refl, fun a i => by rw [parityCorner_sameLabel, add_zero]⟩
  | cons huv _ ih =>
    obtain ⟨z, hz, hzb⟩ := hswitch x huv hcd
    obtain ⟨y, hzy, hyb⟩ := ih z
    refine ⟨y, (Relation.ReflTransGen.single hz).trans hzy, ?_⟩
    intro a i
    rw [hyb, hzb, add_assoc, parityCorner_join]

omit [Fintype L] [Fintype C] in
private theorem all_corner_moves
    (hswitch : ∀ (x : State) {u v : L} {c d : C}, H.Adj u v → c ≠ d →
      ∃ y, step x y ∧ ∀ a i, bad y a i = bad x a i + parityCorner u v c d a i)
    (hconn : H.Preconnected) (root : L) (anchor : C) (m : L → C → ZMod 2)
    (U : Finset (L × C)) (x : State) :
    ∃ y, Relation.ReflTransGen step x y ∧ ∀ a i, bad y a i = bad x a i +
      ∑ p ∈ U, m p.1 p.2 * parityCorner p.1 root p.2 anchor a i := by
  classical
  induction U using Finset.induction_on generalizing x with
  | empty => exact ⟨x, Relation.ReflTransGen.refl, by simp⟩
  | @insert p U hp ih =>
    have recase (hz : ∀ a i, m p.1 p.2 * parityCorner p.1 root p.2 anchor a i = 0) :
        ∃ y, Relation.ReflTransGen step x y ∧ ∀ a i, bad y a i = bad x a i +
          ∑ t ∈ insert p U, m t.1 t.2 * parityCorner t.1 root t.2 anchor a i := by
      obtain ⟨y, hy, hb⟩ := ih x
      exact ⟨y, hy, fun a i => by rw [sum_insert hp, hz, zero_add, ← hb]⟩
    have h01 (a : ZMod 2) : a = 0 ∨ a = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a
    rcases h01 (m p.1 p.2) with hz | ho
    · exact recase (fun _ _ => by rw [hz, zero_mul])
    by_cases hneq : p.2 = anchor
    · exact recase (fun _ _ => by rw [hneq, parityCorner_sameColour, mul_zero])
    obtain ⟨w⟩ := hconn p.1 root
    obtain ⟨z, hz, hzb⟩ := switch_along_walk H step bad hswitch w hneq x
    obtain ⟨y, hzy, hyb⟩ := ih z
    refine ⟨y, hz.trans hzy, ?_⟩
    intro a i
    rw [hyb, hzb, add_assoc, sum_insert hp, ho, one_mul]

/-- After grouped parity is correct, restore individual label parities.
This theorem abstracts only the existence of a single adjacent-pair switch;
it verifies the full composition along the connected switching graph. -/
theorem restore_label_parities
    (hswitch : ∀ (x : State) {u v : L} {c d : C}, H.Adj u v → c ≠ d →
      ∃ y, step x y ∧ ∀ a i, bad y a i = bad x a i + parityCorner u v c d a i)
    (hconn : H.Preconnected) (root : L) (anchor : C) (x : State)
    (hrows : ∀ a : L, ∑ i : C, bad x a i = 0) (hcols : ∀ i : C, ∑ a : L, bad x a i = 0) :
    ∃ y, Relation.ReflTransGen step x y ∧ ∀ a i, bad y a i = 0 := by
  obtain ⟨y, hy, hb⟩ := all_corner_moves H step bad hswitch hconn root anchor (bad x) univ x
  refine ⟨y, hy, ?_⟩
  intro a i
  rw [hb, Fintype.sum_prod_type, parityCorner_decomposition (bad x) root anchor hrows hcols,
    zmodTwo_add_self]

end Corners

end Stiebitz
