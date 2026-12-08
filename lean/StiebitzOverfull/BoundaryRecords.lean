import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity

namespace Stiebitz

open Finset
open scoped BigOperators

variable {I L : Type} [DecidableEq L]

/-- The surviving records that contain all entries of `requirements`. -/
def recordSupport (records : Finset I) (record : I → Finset L) (requirements : Finset L) : Finset I :=
  records.filter (fun i => requirements ⊆ record i)

/-- The maximizer of `support(A) * β^|A|` retains a proportion at least
`β⁻ᴹ` of all records. Requiring any new entry can retain at most a further
proportion `β⁻¹`. In the paper `β = 8 / λ` and `M = 500000`. -/
theorem record_support_maximizer [Fintype L] (records : Finset I) (hne : records.Nonempty)
    (record : I → Finset L) (M : ℕ) (hsize : ∀ i ∈ records, (record i).card ≤ M)
    (β : ℚ) (hβ : 1 ≤ β) : ∃ A : Finset L, A.card ≤ M ∧
      (records.card : ℚ) ≤ β ^ M * ((recordSupport records record A).card : ℚ) ∧
      ∀ x ∉ A, β * ((recordSupport records record (insert x A)).card : ℚ) ≤
        ((recordSupport records record A).card : ℚ) := by
  classical
  let g (A : Finset L) := ((recordSupport records record A).card : ℚ) * β ^ A.card
  obtain ⟨A, _, hmax⟩ := exists_max_image (univ : Finset (Finset L)) g univ_nonempty
  have hzero : g ∅ = (records.card : ℚ) := by simp [g, recordSupport]
  have hbase : (records.card : ℚ) ≤ g A := hzero ▸ hmax ∅ (mem_univ _)
  have hcount : 0 < ((recordSupport records record A).card : ℚ) := by
    have hr : 0 < (records.card : ℚ) := by exact_mod_cast card_pos.mpr hne
    have hg := hr.trans_le hbase
    dsimp [g] at hg
    exact pos_of_mul_pos_left hg (by positivity)
  have hnon : (recordSupport records record A).Nonempty := card_pos.mp (by exact_mod_cast hcount)
  obtain ⟨i, hi⟩ := hnon
  obtain ⟨hiR, hiA⟩ := mem_filter.mp hi
  have hA : A.card ≤ M := (card_le_card hiA).trans (hsize i hiR)
  refine ⟨A, hA, ?_, ?_⟩
  · apply hbase.trans
    rw [show g A = β ^ A.card * ((recordSupport records record A).card : ℚ) by simp [g, mul_comm]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ hA) hcount.le
  · intro x hx
    have hh := hmax (insert x A) (mem_univ _)
    dsimp [g] at hh
    rw [card_insert_of_notMem hx, pow_succ] at hh
    have hh' : (β * ((recordSupport records record (insert x A)).card : ℚ)) * β ^ A.card ≤
        ((recordSupport records record A).card : ℚ) * β ^ A.card := by
      simpa only [mul_left_comm, mul_comm, mul_assoc] using hh
    exact le_of_mul_le_mul_right hh' (by positivity)

/-- Count all retained records at an unlocked vertex by summing the counts
for its possible new cross-label entries. The paper has at most five such
entries per vertex. -/
theorem record_unlocked_bad_count [DecidableEq I] (records : Finset I) (record : I → Finset L)
    (A X : Finset L) (β : ℚ) (hβ : 0 ≤ β) (hX : Disjoint A X)
    (hinsert : ∀ x ∉ A, β * ((recordSupport records record (insert x A)).card : ℚ) ≤
      ((recordSupport records record A).card : ℚ)) :
    β * (((recordSupport records record A).filter (fun i => ¬ Disjoint X (record i))).card : ℚ) ≤
      (X.card : ℚ) * ((recordSupport records record A).card : ℚ) := by
  classical
  let bad := (recordSupport records record A).filter (fun i => ¬ Disjoint X (record i))
  have heq : bad = X.biUnion (fun x => recordSupport records record (insert x A)) := by
    ext i
    simp only [bad, mem_filter, recordSupport, mem_biUnion, insert_subset_iff, disjoint_left]
    grind
  have hcard : bad.card ≤ ∑ x ∈ X, (recordSupport records record (insert x A)).card := by
    rw [heq]
    exact card_biUnion_le
  calc
    _ ≤ β * (∑ x ∈ X, ((recordSupport records record (insert x A)).card : ℚ)) :=
      mul_le_mul_of_nonneg_left (by
        change (bad.card : ℚ) ≤ _
        rw [← Nat.cast_sum]
        exact_mod_cast hcard) hβ
    _ = ∑ x ∈ X, β * ((recordSupport records record (insert x A)).card : ℚ) := by rw [mul_sum]
    _ ≤ ∑ _x ∈ X, ((recordSupport records record A).card : ℚ) := by
      apply sum_le_sum
      intro x hx
      exact hinsert x (fun hA => disjoint_left.mp hX hA hx)
    _ = _ := by simp

end Stiebitz
