import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Counting walks in a threshold support

The recurrence counts all vertex sequences with the required adjacent pairs,
including repeated vertices. This is the notion of walk used in Appendix A.
-/

namespace Stiebitz

open Finset
open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (Adj : V → V → Prop) [DecidableRel Adj]

/-- The number of length-`k` walks from `start` to the final vertex. -/
def walkCount (start : V) : ℕ → V → ℕ
  | 0, v => if start = v then 1 else 0
  | k + 1, v => ∑ u : V, if Adj u v then walkCount start k u else 0

@[simp] theorem walkCount_zero (u v : V) : walkCount Adj u 0 v = (if u = v then 1 else 0) := rfl

theorem walkCount_succ (u : V) (k : ℕ) (v : V) :
    walkCount Adj u (k + 1) v = ∑ x : V, if Adj x v then walkCount Adj u k x else 0 := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel Adj] in
/-- A walk specified recursively by its penultimate vertex and its last adjacency. -/
def WalkData (start : V) : ℕ → V → Type u
  | 0, v => ULift.{u} (PLift (start = v))
  | k + 1, v => Σ u : V, PLift (Adj u v) × WalkData start k u

@[instance_reducible]
def walkDataFintype (start : V) : (k : ℕ) → (v : V) → Fintype (WalkData Adj start k v)
  | 0, v => inferInstanceAs (Fintype (ULift.{u} (PLift (start = v))))
  | k + 1, v =>
    let _ (u : V) := walkDataFintype start k u
    inferInstanceAs (Fintype (Σ u : V, PLift (Adj u v) × WalkData Adj start k u))

instance (start : V) (k : ℕ) (v : V) : Fintype (WalkData Adj start k v) :=
  walkDataFintype Adj start k v

private theorem card_lift_prop (p : Prop) [Decidable p] :
    Fintype.card (PLift p) = if p then 1 else 0 := by
  by_cases hp : p
  · let _ : Unique (PLift p) := ⟨⟨⟨hp⟩⟩, fun _ => Subsingleton.elim _ _⟩
    simp [hp]
  · let _ : IsEmpty (PLift p) := ⟨fun x => hp x.down⟩
    simp [hp]

theorem card_walkData (start : V) (k : ℕ) (v : V) :
    Fintype.card (WalkData Adj start k v) = walkCount Adj start k v := by
  induction k generalizing v with
  | zero =>
      change Fintype.card (ULift.{u} (PLift (start = v))) = _
      rw [Fintype.card_ulift]
      exact card_lift_prop (start = v)
  | succ k ih =>
      change Fintype.card (Σ u : V, PLift (Adj u v) × WalkData Adj start k u) = _
      rw [Fintype.card_sigma, walkCount_succ]
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.card_prod, card_lift_prop, ih u]
      by_cases h : Adj u v <;> simp [h]

theorem walkCount_one_of_adj {u v : V} (h : Adj u v) : walkCount Adj u 1 v = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, walkCount_succ]
  calc
    _ = ∑ w : V, if u = w then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : u = w
      · subst w
        simp [h]
      · simp [hw]
    _ = _ := by simp

/-- If each vertex in `S` receives `M` walks and an endpoint `v` has many
neighbors in `S`, append the last edge at each such neighbor. -/
theorem walkCount_extend_lower (start : V) (k : ℕ) (v : V) (S : Finset V) {M : ℝ}
    (hprev : ∀ u ∈ S, M ≤ (walkCount Adj start k u : ℝ)) :
    M * ((S.filter fun u => Adj u v).card : ℝ) ≤ (walkCount Adj start (k + 1) v : ℝ) := by
  rw [walkCount_succ, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero]
  calc
    _ = ∑ _u ∈ S.filter (fun u => Adj u v), M := by simp [mul_comm]
    _ ≤ ∑ u ∈ S.filter (fun u => Adj u v),
        if Adj u v then (walkCount Adj start k u : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
      simpa [hadj] using hprev u huS
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => by split; exact Nat.cast_nonneg _; exact le_rfl)

/-- Each step with at least `b` available predecessors multiplies the number
of walks at each retained endpoint by `b`. -/
theorem walkCount_along_sets (start : V) (S : ℕ → Finset V) {b : ℝ} (hb : 0 ≤ b)
    (h₀ : ∀ v ∈ S 0, Adj start v)
    (hnext : ∀ k v, v ∈ S (k + 1) → b ≤ ((S k).filter fun u => Adj u v).card) :
    ∀ k v, v ∈ S k → b ^ k ≤ (walkCount Adj start (k + 1) v : ℝ) := by
  intro k
  induction k with
  | zero =>
      intro v hv
      rw [pow_zero, walkCount_one_of_adj Adj (h₀ v hv)]
      norm_num
  | succ k ih =>
      intro v hv
      calc
        b ^ (k + 1) = b ^ k * b := pow_succ b k
        _ ≤ b ^ k * (((S k).filter fun u => Adj u v).card : ℝ) :=
          mul_le_mul_of_nonneg_left (hnext k v hv) (pow_nonneg hb _)
        _ ≤ _ := walkCount_extend_lower Adj start (k + 1) v (S k) ih

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Injecting vertices into a larger support cannot decrease the walk count. -/
theorem walkCount_le_of_embedding (Rel : W → W → Prop) [DecidableRel Rel] (i : V ↪ W)
    (hpres : ∀ u v, Adj u v → Rel (i u) (i v)) (start : V) (k : ℕ) (v : V) :
    walkCount Adj start k v ≤ walkCount Rel (i start) k (i v) := by
  induction k generalizing v with
  | zero => simp [i.injective.eq_iff]
  | succ k ih =>
    rw [walkCount_succ, walkCount_succ]
    calc
      _ ≤ ∑ u : V, if Rel (i u) (i v) then walkCount Rel (i start) k (i u) else 0 := by
        apply Finset.sum_le_sum
        intro u _
        by_cases h : Adj u v
        · simpa only [h, hpres u v h, ↓reduceIte] using ih u
        · simp [h]
      _ = ∑ w ∈ (Finset.univ : Finset V).map i,
          if Rel w (i v) then walkCount Rel (i start) k w else 0 := by rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Relabelling the whole support preserves the walk count. -/
theorem walkCount_eq_of_equiv (Rel : W → W → Prop) [DecidableRel Rel] (i : V ≃ W)
    (hpres : ∀ u v, Adj u v ↔ Rel (i u) (i v)) (start : V) (k : ℕ) (v : V) :
    walkCount Adj start k v = walkCount Rel (i start) k (i v) := by
  apply le_antisymm
  · exact walkCount_le_of_embedding Adj Rel i.toEmbedding (fun u v => (hpres u v).mp) start k v
  · have hrev (a b : W) : Rel a b → Adj (i.symm a) (i.symm b) := by
      intro h
      exact (hpres (i.symm a) (i.symm b)).mpr (by simpa using h)
    simpa using walkCount_le_of_embedding Rel Adj i.symm.toEmbedding hrev (i start) k (i v)

/-- The two-copy lift of an adjacency relation, with every edge changing sides. -/
def liftedAdj (Adj : V → V → Prop) (a b : Bool × V) : Prop := a.1 ≠ b.1 ∧ Adj a.2 b.2

instance : DecidableRel (liftedAdj Adj) := fun a b =>
  inferInstanceAs (Decidable (a.1 ≠ b.1 ∧ Adj a.2 b.2))

/-- The side reached from `false` after a specified number of steps. -/
def alternatingSide : ℕ → Bool
  | 0 => false
  | k + 1 => !(alternatingSide k)

theorem alternatingSide_eq_false_of_even {k : ℕ} (hk : Even k) : alternatingSide k = false := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m + 1 + (m + 1) = (m + m + 1) + 1 by omega]
    simp only [alternatingSide, Bool.not_not, ih]

theorem alternatingSide_eq_true_of_odd {k : ℕ} (hk : Odd k) : alternatingSide k = true := by
  obtain ⟨m, rfl⟩ := hk
  rw [two_mul]
  simp [alternatingSide, alternatingSide_eq_false_of_even ⟨m, rfl⟩]

/-- A prescribed starting copy determines each later side of the cover. -/
theorem lifted_walkCount (start : V) (k : ℕ) (v : V) :
    walkCount (liftedAdj Adj) (false, start) k (alternatingSide k, v) = walkCount Adj start k v := by
  induction k generalizing v with
  | zero => simp [alternatingSide]
  | succ k ih =>
    rw [walkCount_succ, walkCount_succ, Fintype.sum_prod_type, Fintype.sum_bool]
    cases hp : alternatingSide k <;>
      simp [alternatingSide, hp, liftedAdj, ← ih]

end Stiebitz
