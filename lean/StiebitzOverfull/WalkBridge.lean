import StiebitzOverfull.WeightedWalks
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! The walk counts used by the weighted proof agree with Mathlib's walks. -/

namespace Stiebitz

variable {V : Type} [Fintype V] [DecidableEq V]

theorem walkCount_eq_adjMatrix_pow (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    ∀ k v, walkCount H.Adj u k v = (H.adjMatrix ℕ ^ k) u v := by
  intro k
  induction k with
  | zero =>
    intro v
    simp [Matrix.one_apply]
  | succ k ih =>
    intro v
    rw [walkCount_succ, pow_succ, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro w _
    rw [H.adjMatrix_apply, ih w]
    by_cases hw : H.Adj w v <;> simp [hw]

theorem walkCount_eq_finsetWalkLength (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (L : ℕ) : walkCount H.Adj u L v = (H.finsetWalkLength L u v).card := by
  rw [walkCount_eq_adjMatrix_pow, H.adjMatrix_pow_apply_eq_card_walk, H.card_set_walk_length_eq]
  simp

theorem walkCount_congr_relation (A B : V → V → Prop) [DecidableRel A] [DecidableRel B]
    (h : ∀ u v, A u v ↔ B u v) (u : V) : ∀ k v, walkCount A u k v = walkCount B u k v := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    rw [walkCount_succ, walkCount_succ]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : A w v
    · simp [hw, (h w v).mp hw, ih]
    · have hn : ¬ B w v := fun hz => hw ((h w v).mpr hz)
      simp [hw, hn]

end Stiebitz
