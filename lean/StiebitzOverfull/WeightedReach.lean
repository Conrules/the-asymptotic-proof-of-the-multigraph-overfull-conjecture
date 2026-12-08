import StiebitzOverfull.WeightedExpansion
import Mathlib.Algebra.Ring.Parity

/-!
# Alternating expansion and the local walk bound

The reachability sets alternate between the two cell sides. Until the entire
side is reached, a weighted step either fills the other side or increases the
number of endpoints by `tn/8`.
-/

namespace Stiebitz.WeightedCell

open Finset
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {weight : A → B → ℝ} {n D h t : ℝ}

/-- The incoming-weight and cut hypotheses on a surviving cell. -/
structure LocalExpansion (weight : A → B → ℝ) (n D h t : ℝ) : Prop where
  n_pos : 0 < n
  t_pos : 0 < t
  D_nonneg : 0 ≤ D
  D_le : D ≤ 2 * n
  h_nonneg : 0 ≤ h
  h_le : h ≤ t * n / 8
  card_left_le : (Fintype.card A : ℝ) ≤ n
  card_right_le : (Fintype.card B : ℝ) ≤ n
  card_left_ge : n / 40 ≤ (Fintype.card A : ℝ)
  card_right_ge : n / 40 ≤ (Fintype.card B : ℝ)
  weight_le : ∀ a b, weight a b ≤ 1
  left_degree : ∀ a, D - h ≤ degreeLeft weight a ∧ degreeLeft weight a ≤ D
  right_degree : ∀ b, D - h ≤ degreeRight weight b ∧ degreeRight weight b ≤ D
  dense_cut : ∀ (S : Finset A) (T : Finset B), n / 40 ≤ (S.card : ℝ) + T.card →
    n / 40 ≤ (Sᶜ.card : ℝ) + Tᶜ.card → t * n ^ 2 / 2 ≤ cutWeight weight S T
  near_full : (t / 16) * n ≤ D - h - n / 40
  seed_size : n / 40 ≤ D - h - (t / 32) * n

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem sideWeight_transpose (S : Finset B) (T : Finset A) :
    sideWeight (Function.swap weight) S T = sideWeight weight T S := Finset.sum_comm

theorem cutWeight_transpose (S : Finset B) (T : Finset A) :
    cutWeight (Function.swap weight) S T = cutWeight weight T S := by
  simp [cutWeight, sideWeight_transpose, add_comm]

theorem LocalExpansion.transpose (C : LocalExpansion weight n D h t) :
    LocalExpansion (Function.swap weight) n D h t := {
  n_pos := C.n_pos
  t_pos := C.t_pos
  D_nonneg := C.D_nonneg
  D_le := C.D_le
  h_nonneg := C.h_nonneg
  h_le := C.h_le
  card_left_le := C.card_right_le
  card_right_le := C.card_left_le
  card_left_ge := C.card_right_ge
  card_right_ge := C.card_left_ge
  weight_le := fun b a => C.weight_le a b
  left_degree := C.right_degree
  right_degree := C.left_degree
  dense_cut := fun S T h₁ h₂ => by
    rw [cutWeight_transpose]
    exact C.dense_cut T S (by rwa [add_comm]) (by rwa [add_comm])
  near_full := C.near_full
  seed_size := C.seed_size
}

/-- A weighted expansion state records the side and a set on that side. -/
abbrev ReachState (A B : Type*) := Finset A ⊕ Finset B

namespace ReachState

def mass : ReachState A B → ℝ
  | .inl S => S.card
  | .inr T => T.card

def Full : ReachState A B → Prop
  | .inl S => S = Finset.univ
  | .inr T => T = Finset.univ

def NearFull (n : ℝ) : ReachState A B → Prop
  | .inl S => (Sᶜ.card : ℝ) < n / 40
  | .inr T => (Tᶜ.card : ℝ) < n / 40

def endpoints : ReachState A B → Finset (A ⊕ B)
  | .inl S => S.map Function.Embedding.inl
  | .inr T => T.map Function.Embedding.inr

noncomputable def next (weight : A → B → ℝ) (threshold : ℝ) : ReachState A B → ReachState A B
  | .inl S => .inr (highNeighbors weight S threshold)
  | .inr T => .inl (highNeighbors (Function.swap weight) T threshold)

noncomputable def atStep (weight : A → B → ℝ) (threshold : ℝ) (seed : ReachState A B) :
    ℕ → ReachState A B
  | 0 => seed
  | k + 1 => next weight threshold (atStep weight threshold seed k)

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem atStep_zero (weight : A → B → ℝ) (threshold : ℝ) (seed : ReachState A B) :
    atStep weight threshold seed 0 = seed := rfl

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem atStep_succ (weight : A → B → ℝ) (threshold : ℝ) (seed : ReachState A B) (k : ℕ) :
    atStep weight threshold seed (k + 1) = next weight threshold (atStep weight threshold seed k) := rfl

private theorem full_of_nearFull_left (C : LocalExpansion weight n D h t) (S : Finset A)
    (hs : NearFull n (Sum.inl (β := Finset B) S)) :
    Full (next weight ((t / 16) * n) (.inl S)) :=
  highNeighbors_eq_univ_of_small_compl weight S hs C.near_full C.weight_le
    (fun b => (C.right_degree b).1)

theorem full_next_of_nearFull (C : LocalExpansion weight n D h t) (s : ReachState A B)
    (hs : NearFull n s) : Full (next weight ((t / 16) * n) s) := by
  cases s with
  | inl S => exact full_of_nearFull_left C S hs
  | inr T => exact full_of_nearFull_left C.transpose T hs

theorem nearFull_of_full (C : LocalExpansion weight n D h t) (s : ReachState A B) (hs : Full s) :
    NearFull n s := by
  have hn : 0 < n / 40 := by have := C.n_pos; positivity
  rcases s with S | T
  · change S = Finset.univ at hs
    subst S
    simpa [NearFull] using hn
  · change T = Finset.univ at hs
    subst T
    simpa [NearFull] using hn

theorem mass_le (C : LocalExpansion weight n D h t) (s : ReachState A B) : mass s ≤ n := by
  rcases s with S | T
  · exact (Nat.cast_le.mpr (Finset.card_le_univ S)).trans C.card_left_le
  · exact (Nat.cast_le.mpr (Finset.card_le_univ T)).trans C.card_right_le

theorem mass_ge_of_full (C : LocalExpansion weight n D h t) (s : ReachState A B) (hs : Full s) :
    n / 40 ≤ mass s := by
  rcases s with S | T
  · change S = Finset.univ at hs
    subst S
    simpa [mass] using C.card_left_ge
  · change T = Finset.univ at hs
    subst T
    simpa [mass] using C.card_right_ge

private theorem mass_next_of_not_nearFull_left (C : LocalExpansion weight n D h t) (S : Finset A)
    (hS : n / 40 ≤ mass (Sum.inl (β := Finset B) S))
    (hnS : ¬ NearFull n (Sum.inl (β := Finset B) S)) :
    mass (Sum.inl (β := Finset B) S) + t * n / 8 ≤ mass (next weight ((t / 16) * n) (.inl S)) := by
  have hcut := highNeighbors_grow weight n D h t S C.n_pos C.t_pos C.D_nonneg C.D_le
    C.h_nonneg C.h_le C.card_left_le C.card_right_le (fun a => (C.left_degree a).1)
    (fun b => (C.right_degree b).2) C.dense_cut hS (le_of_not_gt hnS)
  have heq : (t / 16) * n = t * n / 16 := by ring
  simpa only [mass, next, heq] using hcut

theorem mass_next_of_not_nearFull (C : LocalExpansion weight n D h t) (s : ReachState A B)
    (hs : n / 40 ≤ mass s) (hns : ¬ NearFull n s) :
    mass s + t * n / 8 ≤ mass (next weight ((t / 16) * n) s) := by
  rcases s with S | T
  · exact mass_next_of_not_nearFull_left C S hs hns
  · exact mass_next_of_not_nearFull_left C.transpose T hs hns

/-- Growing endpoint sets eventually fill their side, after which the
alternating process keeps the whole side at every step. -/
theorem full_atStep_of_large (C : LocalExpansion weight n D h t) (seed : ReachState A B)
    (hseed : n / 40 ≤ mass seed) (k : ℕ) (hk : 8 / t ≤ (k : ℝ)) :
    Full (atStep weight ((t / 16) * n) seed k) := by
  let S := atStep weight ((t / 16) * n) seed
  have δpos : 0 < t * n / 8 := by have := C.t_pos; have := C.n_pos; positivity
  have hnextFull (j : ℕ) (hs : Full (S j)) : Full (S (j + 1)) :=
    full_next_of_nearFull C _ (nearFull_of_full C _ hs)
  have hlarge : ∀ j, n / 40 ≤ mass (S j) := by
    intro j
    induction j with
    | zero => exact hseed
    | succ j ih =>
      by_cases hnear : NearFull n (S j)
      · exact mass_ge_of_full C _ (full_next_of_nearFull C _ hnear)
      · have hstep := mass_next_of_not_nearFull C _ ih hnear
        change mass (S j) + t * n / 8 ≤ mass (S (j + 1)) at hstep
        linarith only [ih, hstep, δpos]
  by_contra hNo
  have hpersist {i j : ℕ} (hi : i ≤ j) (hfull : Full (S i)) : Full (S j) := by
    induction j, hi using Nat.le_induction with
    | base => exact hfull
    | succ j _ ih => exact hnextFull j ih
  have hnever (j : ℕ) (hj : j ≤ k) : ¬ Full (S j) := by
    intro hYes
    exact hNo (hpersist hj hYes)
  have hgrowth (j : ℕ) (hj : j ≤ k) : mass seed + (j : ℝ) * (t * n / 8) ≤ mass (S j) := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have hnear : ¬ NearFull n (S j) := fun hs =>
        hnever (j + 1) hj (full_next_of_nearFull C _ hs)
      have hStep := mass_next_of_not_nearFull C _ (hlarge j) hnear
      change mass (S j) + t * n / 8 ≤ mass (S (j + 1)) at hStep
      push_cast
      linarith only [ih (Nat.le_of_succ_le hj), hStep]
  have hscale := mul_le_mul_of_nonneg_right ((div_le_iff₀ C.t_pos).mp hk) C.n_pos.le
  have hbig : n ≤ (k : ℝ) * (t * n / 8) := by nlinarith only [hscale]
  linarith only [mass_le C (S k), hgrowth k le_rfl, hbig, hseed, C.n_pos]

end ReachState

/-- The support consisting of pairs above the specified weight threshold. -/
def heavyAdj (weight : A → B → ℝ) (β : ℝ) : (A ⊕ B) → (A ⊕ B) → Prop
  | .inl a, .inr b => β ≤ weight a b
  | .inr b, .inl a => β ≤ weight a b
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

noncomputable instance (weight : A → B → ℝ) (β : ℝ) : DecidableRel (heavyAdj weight β) :=
  fun a b => by cases a <;> cases b <;> unfold heavyAdj <;> infer_instance

namespace ReachState

private theorem heavy_predecessors_left (C : LocalExpansion weight n D h t) (S : Finset A)
    (b : B) (hb : b ∈ highNeighbors weight S ((t / 16) * n)) :
    (t / 32) * n ≤ ((S.filter fun a => (t / 32) ≤ weight a b).card : ℝ) := by
  have hS : (S.card : ℝ) ≤ n := (Nat.cast_le.mpr (Finset.card_le_univ _)).trans C.card_left_le
  have hβ : 0 ≤ t / 32 := by have := C.t_pos; positivity
  apply highNeighbors_heavy_predecessors weight S b hβ hS C.weight_le
  simpa only [show 2 * (t / 32) * n = (t / 16) * n by ring] using hb

theorem heavy_predecessors (C : LocalExpansion weight n D h t) (s : ReachState A B) (v : A ⊕ B)
    (hv : v ∈ endpoints (next weight ((t / 16) * n) s)) :
    (t / 32) * n ≤ (((endpoints s).filter fun u => heavyAdj weight (t / 32) u v).card : ℝ) := by
  rcases s with S | T <;> rcases v with a | b
  · simp [endpoints, next] at hv
  · rw [endpoints, Finset.filter_map, Finset.card_map]
    exact heavy_predecessors_left C S b (by simpa [endpoints, next] using hv)
  · rw [endpoints, Finset.filter_map, Finset.card_map]
    exact heavy_predecessors_left C.transpose T a (by simpa [endpoints, next] using hv)
  · simp [endpoints, next] at hv

omit [DecidableEq A] [DecidableEq B] in
private theorem atStep_right_parity (weight : A → B → ℝ) (threshold : ℝ) (seed : Finset B)
    (k : ℕ) : match atStep weight threshold (.inr seed) k with
      | .inl _ => Odd k
      | .inr _ => Even k := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [atStep_succ]
    cases hs : atStep weight threshold (.inr seed) k with
    | inl S =>
      rw [hs] at ih
      exact ih.add_odd odd_one
    | inr T =>
      rw [hs] at ih
      exact ih.add_odd odd_one

omit [DecidableEq A] [DecidableEq B] in
theorem right_endpoint_of_full (weight : A → B → ℝ) (threshold : ℝ) (seed : Finset B)
    (k : ℕ) (hk : Even k) (hfull : Full (atStep weight threshold (.inr seed) k)) (b : B) :
    Sum.inr b ∈ endpoints (atStep weight threshold (.inr seed) k) := by
  have hpar := atStep_right_parity weight threshold seed k
  cases hs : atStep weight threshold (.inr seed) k with
  | inl S =>
    rw [hs] at hpar
    exact ((Nat.not_odd_iff_even.mpr hk) hpar).elim
  | inr T =>
    rw [hs] at hfull
    change T = Finset.univ at hfull
    simp [endpoints, hfull]

end ReachState

/-- In a surviving cell, a left endpoint and a right endpoint have at least
`(tn/32)^k` threshold-support walks of odd length `k+1` once `k ≥ 8/t`. -/
theorem LocalExpansion.many_odd_walks (C : LocalExpansion weight n D h t) (a : A) (b : B)
    (k : ℕ) (heven : Even k) (hk : 8 / t ≤ (k : ℝ)) :
    ((t / 32) * n) ^ k ≤ (walkCount (heavyAdj weight (t / 32)) (Sum.inl a) (k + 1) (Sum.inr b) : ℝ) := by
  let seed : Finset B := Finset.univ.filter (fun b => t / 32 ≤ weight a b)
  let S := ReachState.atStep weight ((t / 16) * n) (.inr seed)
  have hβ : 0 ≤ t / 32 := by have := C.t_pos; positivity
  have hseed : n / 40 ≤ (seed.card : ℝ) := by
    have hsum := sum_le_heavy_card_add (Function.swap weight) (Finset.univ : Finset B) a hβ
      (fun b a => C.weight_le a b)
    have hsum' : degreeLeft weight a ≤ (seed.card : ℝ) + (Fintype.card B : ℝ) * (t / 32) := by
      simpa only [degreeLeft, seed, Finset.card_univ] using hsum
    have hle := mul_le_mul_of_nonneg_right C.card_right_le hβ
    nlinarith only [C.seed_size, (C.left_degree a).1, hsum', hle]
  have hfull := ReachState.full_atStep_of_large C (.inr seed) hseed k hk
  have hb := ReachState.right_endpoint_of_full weight _ seed k heven hfull b
  refine walkCount_along_sets (heavyAdj weight (t / 32)) (Sum.inl a)
    (fun k => ReachState.endpoints (S k)) (mul_nonneg hβ C.n_pos.le) ?_ ?_ k (Sum.inr b) hb
  · rintro (a' | b') h
    · simp [S, ReachState.endpoints] at h
    · change t / 32 ≤ weight a b'
      simpa [S, ReachState.endpoints, seed] using h
  · intro j v hv
    exact ReachState.heavy_predecessors C (S j) v hv

end Stiebitz.WeightedCell
