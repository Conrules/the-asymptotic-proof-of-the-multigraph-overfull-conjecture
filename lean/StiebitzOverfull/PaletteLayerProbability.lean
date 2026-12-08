import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Single-bundle layer probabilities and products over distinct path bundles. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteLayerProbability

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Occupied layer sets for a bundle with a copies, under simple-layer allocation. -/
def layerChoices (a : ℕ) : Finset (Finset I) := (univ : Finset I).powersetCard a

def presentChoices (a : ℕ) (i : I) : Finset (Finset I) :=
  (layerChoices a).filter (i ∈ ·)

def exclusiveChoices (a : ℕ) (i j : I) : Finset (Finset I) :=
  (layerChoices a).filter (fun S => i ∈ S ∧ j ∉ S)

omit [DecidableEq I] in
theorem card_layerChoices (a : ℕ) :
    (layerChoices (I := I) a).card = (Fintype.card I).choose a := by
  simp [layerChoices, Finset.card_powersetCard]

theorem card_presentChoices (a : ℕ) (ha : 0 < a) (i : I) :
    (presentChoices a i).card = (Fintype.card I - 1).choose (a - 1) := by
  have hset : presentChoices a i = (layerChoices a).filter ({i} ⊆ ·) := by
    ext S
    simp [presentChoices]
  rw [hset,layerChoices]
  simpa using Finset.card_filter_powersetCard_subset ({i} : Finset I) univ a
    (Finset.subset_univ _) (by simpa using Nat.succ_le_of_lt ha)

theorem card_exclusiveChoices (a : ℕ) (ha : 0 < a) {i j : I} (hij : i ≠ j) :
    (exclusiveChoices a i j).card = (Fintype.card I - 2).choose (a - 1) := by
  have hset : exclusiveChoices a i j = ((univ.erase j).powersetCard a).filter ({i} ⊆ ·) := by
    ext S
    simp only [exclusiveChoices,layerChoices,Finset.mem_filter,Finset.mem_powersetCard,
      Finset.subset_univ,true_and,Finset.singleton_subset_iff]
    have hsub : S ⊆ univ.erase j ↔ j ∉ S := by
      constructor
      · intro h hj
        exact (Finset.notMem_erase j univ) (h hj)
      · intro h p hp
        exact Finset.mem_erase.mpr ⟨fun he => h (he ▸ hp), Finset.mem_univ _⟩
    rw [hsub]
    tauto
  rw [hset, Finset.card_filter_powersetCard_subset]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Finset.card_singleton, Nat.sub_sub]
  · simpa using hij
  · simpa using Nat.succ_le_of_lt ha

private theorem choose_present_identity (t a : ℕ) (ht : 0 < t) (ha : 0 < a) :
    t * (t-1).choose (a-1) = t.choose a * a := by
  have h := Nat.add_one_mul_choose_eq (t-1) (a-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_add_cancel (by omega : 1 ≤ a)] at h

private theorem choose_exclusive_identity (t a : ℕ) (ha : 0 < a) (ht : a < t) :
    t * (t-1) * (t-2).choose (a-1) = t.choose a * a * (t-a) := by
  have h := Nat.choose_mul_succ_eq (t-2) (a-1)
  have h₁ : t-2+1=t-1 := by omega
  have h₂ : (t-1)-(a-1)=t-a := by omega
  rw [h₁,h₂] at h
  calc
    _ = t * ((t-2).choose (a-1) * (t-1)) := by ring
    _ = (t * (t-1).choose (a-1)) * (t-a) := by rw [h,mul_assoc]
    _ = _ := by rw [choose_present_identity t a (by omega) ha]

/-- A given layer is occupied with probability a/t. -/
theorem present_probability (a : ℕ) (ha : 0 < a) (hat : a ≤ Fintype.card I) (i : I) :
    ((presentChoices a i).card : ℝ) / ((layerChoices (I := I) a).card : ℝ) =
      (a : ℝ) / (Fintype.card I : ℝ) := by
  rw [card_presentChoices a ha i,card_layerChoices]
  let t := Fintype.card I
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hc : 0 < t.choose a := Nat.choose_pos hat
  apply (div_eq_div_iff (by exact_mod_cast hc.ne') (by exact_mod_cast ht.ne')).mpr
  have h := choose_present_identity t a ht ha
  exact_mod_cast (show (t-1).choose (a-1) * t = a * t.choose a by simpa [mul_comm] using h)

noncomputable def exclusiveProbability (a : ℕ) (i j : I) : ℝ :=
  ((exclusiveChoices a i j).card : ℝ) / ((layerChoices (I := I) a).card : ℝ)

/-- A given directed exclusive type has probability a(t-a)/(t(t-1)). -/
theorem exclusive_probability (a : ℕ) (ha : 0 < a) (hat : a < Fintype.card I)
    {i j : I} (hij : i ≠ j) :
    exclusiveProbability a i j =
      (a : ℝ) * ((Fintype.card I : ℝ)-a) /
      ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ)-1)) := by
  rw [exclusiveProbability,card_exclusiveChoices a ha hij,card_layerChoices]
  let t := Fintype.card I
  have ht : 1 < t := by omega
  have hc : 0 < t.choose a := Nat.choose_pos hat.le
  have ht' : (1 : ℝ) < t := by exact_mod_cast ht
  have hden : (t : ℝ) * ((t : ℝ)-1) ≠ 0 := by positivity
  apply (div_eq_div_iff (by exact_mod_cast hc.ne') hden).mpr
  have h := choose_exclusive_identity t a ha hat
  have hr : (t : ℝ) * ((t : ℝ) - 1) * ((t-2).choose (a-1) : ℝ) =
      (t.choose a : ℝ) * a * ((t : ℝ)-a) := by
    have hc := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast [Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_sub (show a ≤ t from hat.le)] at hc
    exact hc
  linear_combination hr

theorem one_div_le_exclusive_probability (a : ℕ) (ha : 0 < a) (hat : a < Fintype.card I)
    {i j : I} (hij : i ≠ j) :
    1 / (Fintype.card I : ℝ) ≤ exclusiveProbability a i j := by
  rw [exclusive_probability a ha hat hij]
  let t : ℝ := Fintype.card I
  have hat' : (a : ℝ) + 1 ≤ t := by
    change (a : ℝ) + 1 ≤ (Fintype.card I : ℝ)
    exact_mod_cast (show a+1 ≤ Fintype.card I by omega)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have ht : 1 < t := by linarith
  have hprod := mul_nonneg (show 0 ≤ (a : ℝ)-1 by linarith) (show 0 ≤ t-(a : ℝ)-1 by linarith)
  have hmul : t-1 ≤ (a : ℝ)*(t-a) := by nlinarith
  calc
    _ = (t-1) / (t * (t-1)) := by
      change 1 / t = _
      field_simp [show t ≠ 0 by linarith, show t-1 ≠ 0 by linarith]
    _ ≤ _ := div_le_div_of_nonneg_right hmul (by positivity)

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The probability of exclusive specifications on distinct bundles is a product.
    In particular, a prescribed alternating path pattern has probability at least t⁻ᵏ. -/
theorem simultaneous_exclusive_probability (a : P → ℕ) (left right : P → I)
    (ha : ∀ p, 0 < a p) (hat : ∀ p, a p < Fintype.card I)
    (hne : ∀ p, left p ≠ right p) :
    let Good := fun p => ↥(exclusiveChoices (a p) (left p) (right p))
    let All := fun p => ↥(layerChoices (I := I) (a p))
    (1 / (Fintype.card I : ℝ))^(Fintype.card P) ≤
      (Fintype.card (∀ p, Good p) : ℝ) / (Fintype.card (∀ p, All p) : ℝ) := by
  classical
  dsimp only
  rw [Fintype.card_pi,Fintype.card_pi]
  simp_rw [Fintype.card_coe,Nat.cast_prod,← Finset.prod_div_distrib]
  calc
    _ = ∏ _p : P, (1 / (Fintype.card I : ℝ)) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity)
      (fun p _ => one_div_le_exclusive_probability (a p) (ha p) (hat p) (hne p))

end Stiebitz.PaletteLayerProbability

