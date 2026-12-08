import StiebitzOverfull.PaletteSignedUnits

/-! Degree changes and supply in a single alternating transfer along a switching path. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteRepair

def alternatingSign (s : ℤ) (j : ℕ) : ℤ := if j % 2 = 0 then s else -s

theorem alternatingSign_succ (s : ℤ) (j : ℕ) :
    alternatingSign s (j+1) = -alternatingSign s j := by
  by_cases h : j % 2 = 0
  · have h' : (j+1) % 2 ≠ 0 := by omega
    simp [alternatingSign,h,h']
  · have h' : (j+1) % 2 = 0 := by omega
    simp [alternatingSign,h,h']

theorem alternatingSign_neg (s : ℤ) (j : ℕ) :
    alternatingSign (-s) j = -alternatingSign s j := by
  by_cases h : j % 2 = 0 <;> simp [alternatingSign,h]

private theorem alternating_endpoint_sum {V : Type} [DecidableEq V]
    (s : ℤ) (path : ℕ → V) (x : V) (k : ℕ) :
    (∑ j ∈ range (k+1), alternatingSign s j *
      ((if path j = x then 1 else 0) + (if path (j+1) = x then 1 else 0))) =
      s * (if path 0 = x then 1 else 0) +
      alternatingSign s k * (if path (k+1) = x then 1 else 0) := by
  induction k with
  | zero => simp [alternatingSign, mul_add, mul_ite]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, alternatingSign_succ]
    ring

variable {I V : Type} [DecidableEq I] [DecidableEq V]

/-- The first child's signed bundle multiplicity after transferring one copy per step. -/
def moveCopies (a : I → ℤ) (bundle : ℕ → I) (s : ℤ) (k : ℕ) (p : I) : ℤ :=
  a p + ∑ j ∈ range (k+1), if bundle j = p then alternatingSign s j else 0

theorem moveCopies_of_not_used (a : I → ℤ) (bundle : ℕ → I) (s : ℤ) (k : ℕ) (p : I)
    (h : ∀ j < k+1, bundle j ≠ p) : moveCopies a bundle s k p = a p := by
  unfold moveCopies
  have hs : (∑ j ∈ range (k+1), if bundle j = p then alternatingSign s j else 0) = 0 :=
    Finset.sum_eq_zero (fun j hj => if_neg (h j (Finset.mem_range.mp hj)))
  rw [hs,add_zero]

theorem moveCopies_of_used (a : I → ℤ) (bundle : ℕ → I) (s : ℤ) (k j : ℕ)
    (hj : j < k+1) (hI : Set.InjOn bundle ↑(range (k+1))) :
    moveCopies a bundle s k (bundle j) = a (bundle j) + alternatingSign s j := by
  unfold moveCopies
  congr 1
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp
  · intro d hd hne
    exact if_neg fun he => hne (hI hd (Finset.mem_range.mpr hj) he)

theorem moveCopies_nonneg (a : I → ℤ) (bundle : ℕ → I) (s : ℤ) (k : ℕ)
    (hs : |s| ≤ 1) (hI : Set.InjOn bundle ↑(range (k+1))) (ha : ∀ p, 0 ≤ a p)
    (hused : ∀ j < k+1, 1 ≤ a (bundle j)) (p : I) :
    0 ≤ moveCopies a bundle s k p := by
  by_cases h : ∃ j < k+1, bundle j = p
  · obtain ⟨j,hj,rfl⟩ := h
    rw [moveCopies_of_used a bundle s k j hj hI]
    have hb := hused j hj
    have hsign : |alternatingSign s j| ≤ 1 := by
      by_cases hk : j % 2 = 0 <;> simpa [alternatingSign,hk] using hs
    have hh := (abs_le.mp hsign).1
    omega
  · rw [moveCopies_of_not_used a bundle s k p (fun j hj he => h ⟨j,hj,he⟩)]
    exact ha p

/-- The two children conserve every parallel bundle. -/
theorem moveCopies_conservation (a b : I → ℤ) (bundle : ℕ → I) (s : ℤ) (k : ℕ) (p : I) :
    moveCopies a bundle s k p + moveCopies b bundle (-s) k p = a p + b p := by
  unfold moveCopies
  have h (j : ℕ) : (if bundle j = p then alternatingSign (-s) j else 0) =
      -(if bundle j = p then alternatingSign s j else 0) := by
    by_cases h : bundle j = p <;> simp [h,alternatingSign_neg]
  simp_rw [h, Finset.sum_neg_distrib]
  ring

/-- Every intermediate incidence cancels. This includes repeated visits to the
    common endpoint of an odd circuit. -/
theorem moveCopies_degree_difference (a : I → ℤ) (bundle : ℕ → I) (path : ℕ → V)
    (incident : V → Finset I) (s : ℤ) (k : ℕ)
    (hloop : ∀ j < k+1, path j ≠ path (j+1))
    (hinc : ∀ j < k+1, ∀ x, bundle j ∈ incident x ↔ path j = x ∨ path (j+1) = x)
    (x : V) :
    (∑ p ∈ incident x, moveCopies a bundle s k p) - ∑ p ∈ incident x, a p =
      s * (if path 0 = x then 1 else 0) +
      alternatingSign s k * (if path (k+1) = x then 1 else 0) := by
  unfold moveCopies
  rw [Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq]
  rw [← alternating_endpoint_sum s path x k]
  apply Finset.sum_congr rfl
  intro j hj
  have hm := hinc j (Finset.mem_range.mp hj) x
  by_cases h₁ : path j = x <;> by_cases h₂ : path (j+1) = x
  · exact False.elim (hloop j (Finset.mem_range.mp hj) (h₁.trans h₂.symm))
  · simp [hm,h₁,h₂]
  · simp [hm,h₁,h₂]
  · simp [hm,h₁,h₂]

/-- The odd closed walk changes the common endpoint by two units of the same sign. -/
theorem moveCopies_odd_closed_endpoint (a : I → ℤ) (bundle : ℕ → I) (path : ℕ → V)
    (incident : V → Finset I) (s : ℤ) (k : ℕ) (hpar : k % 2 = 0)
    (hloop : ∀ j < k+1, path j ≠ path (j+1))
    (hinc : ∀ j < k+1, ∀ x, bundle j ∈ incident x ↔ path j = x ∨ path (j+1) = x)
    (hclosed : path (k+1) = path 0) :
    (∑ p ∈ incident (path 0), moveCopies a bundle s k p) -
      ∑ p ∈ incident (path 0), a p = 2*s := by
  rw [moveCopies_degree_difference a bundle path incident s k hloop hinc]
  simp [hclosed, alternatingSign,hpar]
  ring

end Stiebitz.PaletteRepair

