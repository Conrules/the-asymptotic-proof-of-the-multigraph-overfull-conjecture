import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

namespace Stiebitz

open Finset
open scoped BigOperators

section Balance

variable {C State : Type} [Fintype C] [DecidableEq C]

/-- The squared colour-class energy decreases when up to `k` edges move
from a class whose advantage is greater than `k` to a smaller class. -/
theorem square_energy_decreases (before after : C → ℕ) {a b : C} (hab : a ≠ b)
    (amount : ℕ) (ha : before a = after a + amount) (hb : after b = before b + amount)
    (hother : ∀ i, i ≠ a → i ≠ b → after i = before i)
    (hpos : 0 < amount) (hgap : before b + amount < before a) :
    ∑ i : C, (after i) ^ 2 < ∑ i : C, (before i) ^ 2 := by
  classical
  let C' := ((univ : Finset C).erase a).erase b
  have haU : a ∈ (univ : Finset C) := mem_univ _
  have hbU : b ∈ (univ : Finset C).erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  have hsum (f : C → ℕ) : ∑ i : C, f i = (∑ i ∈ C', f i) + f b + f a := by
    dsimp [C']
    rw [sum_erase_add (s := univ.erase a) (f := f) hbU, sum_erase_add (s := univ) (f := f) haU]
  have hsame : (∑ i ∈ C', (after i) ^ 2) = ∑ i ∈ C', (before i) ^ 2 := by
    apply sum_congr rfl
    intro i hi
    rw [hother i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1]
  have hstrict : (after b) ^ 2 + (after a) ^ 2 < (before b) ^ 2 + (before a) ^ 2 := by
    have hdelta : 0 < 2 * amount * (after a - before b) :=
      Nat.mul_pos (Nat.mul_pos (by decide) hpos) (Nat.sub_pos_of_lt (by omega))
    have hh : after a - before b + before b = after a := Nat.sub_add_cancel (by omega)
    have hp := congrArg (fun n : ℕ => 2 * amount * n) hh
    nlinarith [ha, hb, hp]
  rw [hsum, hsum, hsame]
  omega

/-- Retain all colouring constraints while balancing the colour sizes. The
move input is a parity-preserving transfer of one to `k` edges whenever
two colours differ by more than `k`; the conclusion uses the least energy
among all states satisfying the constraints. -/
theorem exists_balanced_class_sizes (allowed : State → Prop) (size : State → C → ℕ) (k : ℕ)
    (initial : State) (hinit : allowed initial)
    (canTransfer : ∀ x, allowed x → ∀ a b, size x b + k < size x a →
      ∃ y, allowed y ∧ ∃ amount : ℕ, 0 < amount ∧ amount ≤ k ∧
        size x a = size y a + amount ∧ size y b = size x b + amount ∧
        ∀ i, i ≠ a → i ≠ b → size y i = size x i) :
    ∃ x, allowed x ∧ ∀ a b, size x a ≤ size x b + k := by
  classical
  let energy (x : State) := ∑ i : C, (size x i) ^ 2
  let attainable (n : ℕ) := ∃ x, allowed x ∧ energy x = n
  have hP : ∃ n, attainable n := ⟨energy initial, initial, hinit, rfl⟩
  obtain ⟨x, hx, hxE⟩ := Nat.find_spec hP
  refine ⟨x, hx, fun a b => ?_⟩
  by_contra! hbad
  have hab : a ≠ b := by intro h; subst b; omega
  obtain ⟨y, hy, amount, hpos, hbound, hA, hB, hOther⟩ := canTransfer x hx a b hbad
  have hyE : energy y < energy x :=
    square_energy_decreases (size x) (size y) hab amount hA hB hOther hpos (by omega)
  exact (not_le_of_gt (hxE ▸ hyE)) (Nat.find_min' hP ⟨y, hy, rfl⟩)

end Balance

section Circuits

variable {I J : Type} [DecidableEq I]

/-- A positive imbalance among disjoint groups of alternating components
has a positive circuit contribution. If each circuit uses at most `k`
components, each contributing at most one, that transfer is at most `k`. -/
theorem exists_bounded_positive_circuit_transfer (circuits : Finset J) (pieces : J → Finset I)
    (weight : I → ℤ) (k : ℕ) (hdis : (circuits : Set J).PairwiseDisjoint pieces)
    (hsize : ∀ circuit ∈ circuits, (pieces circuit).card ≤ k)
    (hw : ∀ i ∈ circuits.biUnion pieces, weight i ≤ 1)
    (hpositive : 0 < ∑ i ∈ circuits.biUnion pieces, weight i) :
    ∃ circuit ∈ circuits, 0 < ∑ i ∈ pieces circuit, weight i ∧ ∑ i ∈ pieces circuit, weight i ≤ k := by
  classical
  have hpos : ∃ circuit ∈ circuits, 0 < ∑ i ∈ pieces circuit, weight i := by
    by_contra! hn
    rw [sum_biUnion hdis] at hpositive
    exact (not_le_of_gt hpositive) (sum_nonpos hn)
  obtain ⟨circuit, hC, hc⟩ := hpos
  refine ⟨circuit, hC, hc, ?_⟩
  calc
    _ ≤ ∑ _i ∈ pieces circuit, (1 : ℤ) := by
      apply sum_le_sum
      intro i hi
      exact hw i (mem_biUnion.mpr ⟨circuit, hC, hi⟩)
    _ = ((pieces circuit).card : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast hsize circuit hC

end Circuits

end Stiebitz
