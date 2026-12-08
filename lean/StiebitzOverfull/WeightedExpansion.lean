import StiebitzOverfull.WeightedWalks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local expansion in a surviving cell of the weighted double cover

The two cell sides are separate finite types. All weights are normalized by
the multiplicity bound. The cell cut estimate yields a quantitative increase
in the weighted reachable sets, which are then read in the threshold support.
-/

namespace Stiebitz.WeightedCell

open Finset
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (weight : A → B → ℝ)

def sideWeight (S : Finset A) (T : Finset B) : ℝ := ∑ a ∈ S, ∑ b ∈ T, weight a b

def cutWeight (S : Finset A) (T : Finset B) : ℝ :=
  sideWeight weight S Tᶜ + sideWeight weight Sᶜ T

def degreeLeft (a : A) : ℝ := ∑ b : B, weight a b

def degreeRight (b : B) : ℝ := ∑ a : A, weight a b

theorem cutWeight_eq (S : Finset A) (T : Finset B) :
    cutWeight weight S T = (∑ b ∈ T, degreeRight weight b) - (∑ a ∈ S, degreeLeft weight a) +
      2 * sideWeight weight S Tᶜ := by
  have hL : sideWeight weight S T + sideWeight weight S Tᶜ = ∑ a ∈ S, degreeLeft weight a := by
    rw [sideWeight, sideWeight, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => T.sum_add_sum_compl (weight a))
  have hR : sideWeight weight S T + sideWeight weight Sᶜ T = ∑ b ∈ T, degreeRight weight b := by
    unfold sideWeight
    rw [Finset.sum_comm (s := S) (t := T), Finset.sum_comm (s := Sᶜ) (t := T), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => S.sum_add_sum_compl (fun a => weight a b))
  unfold cutWeight
  linarith only [hL, hR]

/-- Endpoints with at least the prescribed incoming weight from the preceding set. -/
noncomputable def highNeighbors (S : Finset A) (threshold : ℝ) : Finset B :=
  Finset.univ.filter (fun b => threshold ≤ ∑ a ∈ S, weight a b)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
@[simp] theorem mem_highNeighbors {S : Finset A} {threshold : ℝ} {b : B} :
    b ∈ highNeighbors weight S threshold ↔ threshold ≤ ∑ a ∈ S, weight a b := by
  simp [highNeighbors]

/-- The weighted-neighbor set grows by at least `tn/8` while the preceding
set and its complement on its side each contain at least `n/40` vertices. -/
theorem highNeighbors_grow (n D h t : ℝ) (S : Finset A)
    (hn : 0 < n) (ht : 0 < t) (hD₀ : 0 ≤ D) (hD : D ≤ 2 * n)
    (hh₀ : 0 ≤ h) (hh : h ≤ t * n / 8)
    (hA : (Fintype.card A : ℝ) ≤ n) (hB : (Fintype.card B : ℝ) ≤ n)
    (hleft : ∀ a, D - h ≤ degreeLeft weight a) (hright : ∀ b, degreeRight weight b ≤ D)
    (hcut : ∀ (U : Finset A) (T : Finset B), n / 40 ≤ (U.card : ℝ) + T.card →
      n / 40 ≤ (Uᶜ.card : ℝ) + Tᶜ.card → t * n ^ 2 / 2 ≤ cutWeight weight U T)
    (hS : n / 40 ≤ (S.card : ℝ)) (hSc : n / 40 ≤ (Sᶜ.card : ℝ)) :
    (S.card : ℝ) + t * n / 8 ≤ ((highNeighbors weight S (t * n / 16)).card : ℝ) := by
  let T := highNeighbors weight S (t * n / 16)
  have htpos : 0 < t * n := mul_pos ht hn
  have hScard : (S.card : ℝ) ≤ n :=
    (Nat.cast_le.mpr (Finset.card_le_univ _)).trans hA
  have hTccard : (Tᶜ.card : ℝ) ≤ n :=
    (Nat.cast_le.mpr (Finset.card_le_univ _)).trans hB
  have hc := hcut S T
    (hS.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    (hSc.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hleftSum : (S.card : ℝ) * (D - h) ≤ ∑ a ∈ S, degreeLeft weight a := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) (fun a _ => hleft a))
  have hrightSum : (∑ b ∈ T, degreeRight weight b) ≤ T.card * D := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := T) (fun b _ => hright b))
  have hlight : sideWeight weight S Tᶜ ≤ n * (t * n / 16) := by
    unfold sideWeight
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _b ∈ Tᶜ, t * n / 16 := by
        apply Finset.sum_le_sum
        intro b hb
        have hnot : ¬t * n / 16 ≤ ∑ a ∈ S, weight a b := fun h =>
          Finset.mem_compl.mp hb ((mem_highNeighbors weight).mpr h)
        exact (lt_of_not_ge hnot).le
      _ = (Tᶜ.card : ℝ) * (t * n / 16) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hTccard (by positivity)
  have hhScaled : (S.card : ℝ) * h ≤ n * (t * n / 8) := by
    exact mul_le_mul hScard hh hh₀ hn.le
  rw [cutWeight_eq weight] at hc
  have hgap : t * n ^ 2 / 4 ≤ D * ((T.card : ℝ) - S.card) := by
    nlinarith only [hc, hleftSum, hrightSum, hlight, hhScaled]
  have htn : 0 < t * n ^ 2 / 4 := by positivity
  have hdiff : 0 ≤ (T.card : ℝ) - S.card := by
    by_contra hd
    have hmul := mul_nonpos_of_nonneg_of_nonpos hD₀ (le_of_lt (lt_of_not_ge hd))
    linarith only [hmul, hgap, htn]
  have hmul := mul_le_mul_of_nonneg_right hD hdiff
  have hscaled : (2 * n) * (t * n / 8) ≤ (2 * n) * ((T.card : ℝ) - S.card) := by
    nlinarith only [hgap, hmul]
  have hres := le_of_mul_le_mul_left hscaled (by positivity : 0 < 2 * n)
  change (S.card : ℝ) + t * n / 8 ≤ T.card
  linarith only [hres]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- The number of edges of weight at least `β` into a prescribed set bounds
its incoming weight, since every individual weight is at most one. -/
theorem sum_le_heavy_card_add (S : Finset A) (b : B) {β : ℝ} (hβ : 0 ≤ β)
    (hweight : ∀ a b, weight a b ≤ 1) :
    (∑ a ∈ S, weight a b) ≤ ((S.filter fun a => β ≤ weight a b).card : ℝ) + S.card * β := by
  classical
  have hcount : ((S.filter fun a => β ≤ weight a b).card : ℝ) =
      ∑ a ∈ S, if β ≤ weight a b then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  calc
    _ ≤ ∑ a ∈ S, ((if β ≤ weight a b then (1 : ℝ) else 0) + β) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases hw : β ≤ weight a b
      · simp only [hw, ↓reduceIte]
        exact (hweight a b).trans (le_add_of_nonneg_right hβ)
      · simpa [hw] using (lt_of_not_ge hw).le
    _ = _ := by rw [Finset.sum_add_distrib, hcount]; simp [nsmul_eq_mul]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- At each weighted-neighbor step all new endpoints have sufficiently many
threshold-support predecessors for the multiplicative walk recurrence. -/
theorem highNeighbors_heavy_predecessors (S : Finset A) (b : B) {β n : ℝ}
    (hβ : 0 ≤ β) (hS : (S.card : ℝ) ≤ n) (hweight : ∀ a b, weight a b ≤ 1)
    (hb : b ∈ highNeighbors weight S (2 * β * n)) :
    β * n ≤ ((S.filter fun a => β ≤ weight a b).card : ℝ) := by
  have hb' := (mem_highNeighbors weight).mp hb
  have hsum := sum_le_heavy_card_add weight S b hβ hweight
  have hmul := mul_le_mul_of_nonneg_right hS hβ
  nlinarith only [hb', hsum, hmul]

omit [DecidableEq B] in
/-- A set with a sufficiently small missing part reaches the entire other
side at the next weighted-neighbor step. -/
theorem highNeighbors_eq_univ_of_small_compl (S : Finset A) {D h g n : ℝ}
    (hS : (Sᶜ.card : ℝ) < n / 40) (hD : g * n ≤ D - h - n / 40)
    (hweight : ∀ a b, weight a b ≤ 1) (hdegree : ∀ b, D - h ≤ degreeRight weight b) :
    highNeighbors weight S (g * n) = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true, mem_highNeighbors]
  have hsum : (∑ a ∈ Sᶜ, weight a b) ≤ (Sᶜ.card : ℝ) := by
    simpa using Finset.sum_le_sum (s := Sᶜ) (fun a _ => hweight a b)
  have hsplit : (∑ a ∈ S, weight a b) + (∑ a ∈ Sᶜ, weight a b) = degreeRight weight b :=
    S.sum_add_sum_compl _
  linarith only [hS, hD, hsum, hsplit, hdegree b]

end Stiebitz.WeightedCell
