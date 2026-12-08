import StiebitzOverfull.RegularizationArithmetic
import StiebitzOverfull.Counting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The cyclic assignment of old degree deficits to the new vertices in §2. -/

open Finset
open scoped BigOperators

namespace Stiebitz.SlotAllocation

/-- Number of visits to column `i` in the first `N` steps of a cycle of length `r`. -/
def visits {r : ℕ} (i : Fin r) (N : ℕ) : ℕ := (N + (r - 1 - i.val)) / r

theorem visits_mono {r : ℕ} (i : Fin r) : Monotone (visits i) := fun _ _ h =>
  Nat.div_le_div_right (Nat.add_le_add_right h _)

@[simp] theorem visits_zero {r : ℕ} (i : Fin r) : visits i 0 = 0 :=
  Nat.div_eq_of_lt (by have := i.isLt; omega)

theorem visits_add_mul {r : ℕ} (i : Fin r) (N k : ℕ) :
    visits i (N + r * k) = visits i N + k := by
  unfold visits
  rw [show N + r * k + (r - 1 - i.val) = (N + (r - 1 - i.val)) + r * k by ac_rfl]
  exact Nat.add_mul_div_left _ _ i.pos

private theorem card_fin_lt {r s : ℕ} (h : s ≤ r) :
    (univ.filter fun i : Fin r => i.val < s).card = s := by
  let emb : Fin s ↪ Fin r := ⟨Fin.castLE h, fun _ _ he =>
    Fin.ext (congrArg (fun k : Fin r => k.val) he)⟩
  have heq : univ.filter (fun i : Fin r => i.val < s) = (univ : Finset (Fin s)).map emb := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, by exact Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem visits_div_mod {r : ℕ} (i : Fin r) (N : ℕ) :
    visits i N = N / r + if i.val < N % r then 1 else 0 := by
  have hmod := Nat.mod_lt N i.pos
  have hi := i.isLt
  have hN : N % r + r * (N / r) = N := Nat.mod_add_div _ _
  have hparts : visits i N = visits i (N % r) + N / r := by
    rw [← visits_add_mul, hN]
  rw [hparts]
  unfold visits
  by_cases hle : i.val < N % r
  · rw [if_pos hle]
    have hlow : r ≤ N % r + (r - 1 - i.val) := by omega
    have hhi : N % r + (r - 1 - i.val) < r * 2 := by omega
    have hone := Nat.div_eq_of_lt (a := N % r + (r - 1 - i.val) - r) (b := r) (by omega)
    have hrewrite : (N % r + (r - 1 - i.val)) / r = 1 := by
      conv_lhs => rw [show N % r + (r - 1 - i.val) =
        (N % r + (r - 1 - i.val) - r) + r * 1 by omega]
      rw [Nat.add_mul_div_left _ _ i.pos, hone, Nat.zero_add]
    omega
  · rw [if_neg hle, Nat.div_eq_of_lt (show N % r + (r - 1 - i.val) < r by omega), Nat.zero_add,
      Nat.add_zero]

theorem sum_visits {r N : ℕ} (hr : 0 < r) : ∑ i : Fin r, visits i N = N := by
  simp_rw [visits_div_mod]
  rw [Finset.sum_add_distrib, ← Finset.card_filter, card_fin_lt (Nat.mod_lt _ hr).le]
  simpa [Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div N r)

/-- If the totals in the corresponding lists of slots differ by at most one,
    then any two column loads from the cyclic allocations differ by at most one. -/
theorem visits_compare {r N M : ℕ} (i j : Fin r) (h : N ≤ M + 1) :
    visits i N ≤ visits j M + 1 := by
  have hi := i.isLt
  have hj := j.isLt
  unfold visits
  rw [← Nat.add_mul_div_left _ _ i.pos]
  apply Nat.div_le_div_right
  omega

/-- A consecutive segment of slots contributes to the columns by the difference
    between two prefix visit counts. -/
def interval {r : ℕ} (start width : ℕ) (i : Fin r) : ℕ :=
  visits i (start + width) - visits i start

theorem interval_le {r start width cap : ℕ} (i : Fin r) (h : width ≤ r * cap) :
    interval start width i ≤ cap := by
  have hm := visits_mono i (Nat.add_le_add_left h start)
  rw [visits_add_mul] at hm
  unfold interval
  omega

theorem sum_interval {r : ℕ} (hr : 0 < r) (start width : ℕ) :
    ∑ i : Fin r, interval start width i = width := by
  have hterm (i : Fin r) : interval start width i + visits i start = visits i (start + width) :=
    Nat.sub_add_cancel (visits_mono i (Nat.le_add_right _ _))
  have hsum := Finset.sum_congr (s₁ := (univ : Finset (Fin r))) rfl (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, sum_visits hr, sum_visits hr] at hsum
  omega

private def offset (a : ℕ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ range j, a k

private theorem offset_succ (a : ℕ → ℕ) (j : ℕ) : offset a (j + 1) = offset a j + a j :=
  Finset.sum_range_succ a j

private theorem sum_interval_offset {r : ℕ} (i : Fin r) (a : ℕ → ℕ) (j : ℕ) :
    ∑ k ∈ range j, interval (offset a k) (a k) i = visits i (offset a j) := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
      rw [Finset.sum_range_succ, ih, offset_succ]
      have hm := visits_mono i (Nat.le_add_right (offset a j) (a j))
      unfold interval
      omega

/-- Allocate each row consecutively, visiting columns cyclically. The formula
    gives exact row sums and exact total loads for all columns. -/
theorem cyclic_allocation {r : ℕ} (hr : 0 < r) {V : Type} [Fintype V] (f : V → ℕ) :
    ∃ a : V → Fin r → ℕ,
      (∀ v, ∑ i : Fin r, a v i = f v) ∧
      (∀ v k, f v ≤ r * k → ∀ i, a v i ≤ k) ∧
      ∀ i, ∑ v : V, a v i = visits i (∑ v : V, f v) := by
  classical
  let e := Fintype.equivFin V
  let g (j : ℕ) := if hj : j < Fintype.card V then f (e.symm ⟨j, hj⟩) else 0
  have hg (j : Fin (Fintype.card V)) : g j.val = f (e.symm j) := by
    simp [g, j.isLt]
  let a (v : V) (i : Fin r) := interval (offset g (e v).val) (g (e v).val) i
  refine ⟨a, ?_, ?_, ?_⟩
  · intro v
    rw [show (∑ i : Fin r, a v i) = g (e v).val from sum_interval hr .., hg, e.symm_apply_apply]
  · intro v k hv i
    apply interval_le
    rwa [hg, e.symm_apply_apply]
  · intro i
    have htotal : offset g (Fintype.card V) = ∑ v : V, f v := by
      rw [offset, ← Fin.sum_univ_eq_sum_range]
      simp_rw [hg]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [← htotal, ← sum_interval_offset]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- A balanced distribution over finitely many columns is bounded by any integer
    upper bound on the average. -/
theorem load_le_of_balanced {I : Type} [Fintype I] (load : I → ℕ) (c : ℕ)
    (hbal : ∀ i j, load i ≤ load j + 1) (htotal : ∑ i, load i ≤ Fintype.card I * c) :
    ∀ i, load i ≤ c := by
  intro i
  by_contra hneg
  have hall (j : I) : c ≤ load j := by have := hbal i j; omega
  have hlt : ∑ _j : I, c < ∑ j : I, load j :=
    Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, by omega⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  omega

/-- Least natural number at least the average when `t > 0`. -/
def ceilingLoad (B t : ℕ) : ℕ := (B + t - 1) / t

theorem le_mul_ceilingLoad (B t : ℕ) (ht : 0 < t) : B ≤ t * ceilingLoad B t := by
  have hd := Nat.mod_add_div (B + t - 1) t
  have hm := Nat.mod_lt (B + t - 1) ht
  unfold ceilingLoad
  omega

theorem ceilingLoad_mul_le (B t : ℕ) : ceilingLoad B t * t ≤ B + t := by
  have hd := Nat.mod_add_div (B + t - 1) t
  rw [ceilingLoad, Nat.mul_comm]
  omega

end Stiebitz.SlotAllocation

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

/-- The two columns after distributing the split deficits cyclically to their new vertices. -/
structure CyclicSlotAssignment (q μ r c : ℕ) where
  copies : V → (Fin r ⊕ Fin r) → ℕ
  row : ∀ v, ∑ w, copies v w = q - G.degree v
  cap : ∀ v w, copies v w ≤ μ
  balanced : ∀ w z, (∑ v, copies v w) ≤ (∑ v, copies v z) + 1
  load : ∀ w, (∑ v, copies v w) ≤ c
  safe : ∀ S : Finset V, Even S.card → ∀ w,
    2 * (G.insideEdges S).card + 2 * (∑ v ∈ S, copies v w) ≤ q * S.card

/-- Turn a split of the old deficits into the concrete old–new slot assignment.
    The low-capacity shores are protected by their split totals and the remaining
    shores by the global load cap. -/
theorem exists_cyclic_slot_assignment (q μ r c : ℕ) (hr : 0 < r)
    (f₁ f₂ : V → ℕ) (hrow : ∀ v, f₁ v + f₂ v = q - G.degree v)
    (hcap₁ : ∀ v, f₁ v ≤ r * μ) (hcap₂ : ∀ v, f₂ v ≤ r * μ)
    (hbal₁ : (∑ v, f₁ v) ≤ (∑ v, f₂ v) + 1)
    (hbal₂ : (∑ v, f₂ v) ≤ (∑ v, f₁ v) + 1)
    (havg : (∑ v, f₁ v) + (∑ v, f₂ v) ≤ (r + r) * c) (hc : 2 * c ≤ q)
    (hsmall : ∀ S : Finset V, Even S.card → q * S.card < q + 2 * (G.insideEdges S).card →
      (2 * (G.insideEdges S).card + 2 * (∑ v ∈ S, f₁ v) ≤ q * S.card) ∧
      (2 * (G.insideEdges S).card + 2 * (∑ v ∈ S, f₂ v) ≤ q * S.card)) :
    Nonempty (G.CyclicSlotAssignment q μ r c) := by
  classical
  obtain ⟨a₁, hsum₁, hpair₁, htotal₁⟩ := SlotAllocation.cyclic_allocation hr f₁
  obtain ⟨a₂, hsum₂, hpair₂, htotal₂⟩ := SlotAllocation.cyclic_allocation hr f₂
  let a (v : V) : (Fin r ⊕ Fin r) → ℕ := Sum.elim (a₁ v) (a₂ v)
  have hpair (v : V) (w : Fin r ⊕ Fin r) : a v w ≤ μ := by
    cases w with
    | inl i => exact hpair₁ v μ (hcap₁ v) i
    | inr i => exact hpair₂ v μ (hcap₂ v) i
  have hbal (w z : Fin r ⊕ Fin r) : (∑ v, a v w) ≤ (∑ v, a v z) + 1 := by
    cases w <;> cases z
    · simp only [a, Sum.elim_inl, htotal₁]
      exact SlotAllocation.visits_compare _ _ (Nat.le_succ _)
    · simp only [a, Sum.elim_inl, Sum.elim_inr, htotal₁, htotal₂]
      exact SlotAllocation.visits_compare _ _ hbal₁
    · simp only [a, Sum.elim_inl, Sum.elim_inr, htotal₁, htotal₂]
      exact SlotAllocation.visits_compare _ _ hbal₂
    · simp only [a, Sum.elim_inr, htotal₂]
      exact SlotAllocation.visits_compare _ _ (Nat.le_succ _)
  have htotal : (∑ w : Fin r ⊕ Fin r, ∑ v, a v w) ≤ Fintype.card (Fin r ⊕ Fin r) * c := by
    simp only [Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr, Fintype.card_sum, Fintype.card_fin]
    rw [Finset.sum_comm (f := fun i v => a₁ v i), Finset.sum_comm (f := fun i v => a₂ v i)]
    simpa only [hsum₁, hsum₂] using havg
  have hload := SlotAllocation.load_le_of_balanced (fun w => ∑ v, a v w) c hbal htotal
  refine ⟨⟨a, ?_, hpair, hbal, hload, ?_⟩⟩
  · intro v
    simp only [Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr, hsum₁, hsum₂, hrow]
  · intro S heven w
    by_cases hs : q * S.card < q + 2 * (G.insideEdges S).card
    · obtain ⟨hs₁, hs₂⟩ := hsmall S heven hs
      cases w with
      | inl i =>
          have hle (v : V) : a₁ v i ≤ f₁ v := by
            rw [← hsum₁]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have h := Finset.sum_le_sum (s := S) (fun v _ => hle v)
          change _ + 2 * (∑ v ∈ S, a₁ v i) ≤ _
          omega
      | inr i =>
          have hle (v : V) : a₂ v i ≤ f₂ v := by
            rw [← hsum₂]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have h := Finset.sum_le_sum (s := S) (fun v _ => hle v)
          change _ + 2 * (∑ v ∈ S, a₂ v i) ≤ _
          omega
    · have hle : (∑ v ∈ S, a v w) ≤ ∑ v, a v w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      have hwide := hload w
      omega

end Stiebitz.Multigraph
