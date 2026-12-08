import StiebitzOverfull.BoundaryRecords
import StiebitzOverfull.BoundaryRecolouringBounds
import Mathlib.Algebra.BigOperators.Fin

/-! The two finite selections of records in Appendix B. The first removes
overlong records. The second implements the multiplicative maximizer,
discards records using a forbidden copy, and chooses a common pairing. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz

private theorem record_edgeFraction_le_hundredth : boundaryEdgeFraction ≤ 1 / 100 := by
  unfold boundaryEdgeFraction boundarySwitchWeight
  linarith [boundaryReserveFraction_le_one]

private theorem budget_gt_720 {q μ : ℕ} (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ) : (720 : ℚ) < q := by
  have hμ' : (1 : ℚ) ≤ μ := by exact_mod_cast hμ
  exact boundaryDegreeRatio_gt_720.trans_le (hD.trans (div_le_self (Nat.cast_nonneg q) hμ'))

/-- At most 120000 q / (M+1) colours have overlong records, so eliminating
those, the at most three marked colours and the excluded leaf colours
leaves at least half the original colours. -/
theorem boundary_records_after_trimming {L : Type} {q μ : ℕ}
    (record : Fin q → Finset L) (marked leaf : Finset (Fin q))
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hmark : marked.card ≤ 3) (hleaf : (leaf.card : ℚ) ≤ boundaryEdgeFraction * q)
    (hcost : ∑ c : Fin q, (record c).card ≤ 120000 * q) :
    let kept := (univ.filter fun c => (record c).card ≤ boundaryRecordLimit) \ (marked ∪ leaf)
    (q : ℚ) / 2 ≤ kept.card ∧ ∀ c ∈ kept, (record c).card ≤ boundaryRecordLimit := by
  let long : Finset (Fin q) := univ.filter fun c => boundaryRecordLimit < (record c).card
  have hlong : (boundaryRecordLimit + 1) * long.card ≤ 120000 * q := by
    calc
      _ = ∑ _c ∈ long, (boundaryRecordLimit + 1) := by simp [mul_comm]
      _ ≤ ∑ c ∈ long, (record c).card := by
        apply sum_le_sum
        intro c hc
        exact Nat.succ_le_of_lt (mem_filter.mp hc).2
      _ ≤ ∑ c : Fin q, (record c).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
      _ ≤ _ := hcost
  let removed := long ∪ (marked ∪ leaf)
  have hremoved : removed.card ≤ long.card + (marked.card + leaf.card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  let kept := (univ.filter fun c : Fin q => (record c).card ≤ boundaryRecordLimit) \ (marked ∪ leaf)
  have heq : kept = removedᶜ := by
    ext c
    simp [kept, removed, long, not_lt]
  have htotal : kept.card + removed.card = q := by
    rw [heq, card_compl, Fintype.card_fin]
    have hcap := card_le_univ removed
    rw [Fintype.card_fin] at hcap
    exact Nat.sub_add_cancel hcap
  have hlongQ : (500001 : ℚ) * long.card ≤ 120000 * (q : ℚ) := by
    have hM : boundaryRecordLimit = 500000 := by decide
    rw [hM] at hlong
    exact_mod_cast hlong
  have hleafQ : (leaf.card : ℚ) ≤ (q : ℚ) / 100 := by
    calc
      _ ≤ boundaryEdgeFraction * ↑q := hleaf
      _ ≤ (1 / 100 : ℚ) * ↑q :=
        mul_le_mul_of_nonneg_right record_edgeFraction_le_hundredth (Nat.cast_nonneg q)
      _ = _ := by ring
  have hmarkQ : (marked.card : ℚ) ≤ 3 := by exact_mod_cast hmark
  have hremoveQ : (removed.card : ℚ) ≤ long.card + (marked.card + leaf.card) := by exact_mod_cast hremoved
  have htotalQ : (kept.card : ℚ) + removed.card = q := by exact_mod_cast htotal
  refine ⟨?_, fun c hc => (mem_filter.mp (mem_sdiff.mp hc).1).2⟩
  change (q : ℚ) / 2 ≤ kept.card
  linarith only [hlongQ, hleafQ, hmarkQ, hremoveQ, htotalQ, budget_gt_720 hμ hD]

private theorem power_comparison_for_records :
    (boundarySwitchWeight / 10) ^ boundaryRecordLimit *
      (8 / boundarySwitchWeight) ^ boundaryRecordLimit ≤ (5 : ℚ) / 8 := by
  rw [← mul_pow, show (boundarySwitchWeight / 10) * (8 / boundarySwitchWeight) = (4 : ℚ) / 5 by
    norm_num [boundarySwitchWeight]]
  have hM : 3 ≤ boundaryRecordLimit := by decide
  calc
    _ ≤ ((4 : ℚ) / 5) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hM
    _ ≤ _ := by norm_num

private theorem boundary_locked_cost {q μ : ℕ} (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ) :
    (μ : ℚ) * (boundaryRecordLimit : ℚ)^2 ≤ boundaryReserveFraction * q / 10^9 := by
  have hM : (0 : ℚ) ≤ boundaryRecordLimit := by positivity
  have hsq : (boundaryRecordLimit : ℚ)^2 ≤ ((boundaryRecordLimit : ℚ) + 1)^2 := by nlinarith
  have h' := mul_le_mul_of_nonneg_left hsq (show (0 : ℚ) ≤ 10^9 * μ by positivity)
  have hρq : (0 : ℚ) ≤ boundaryReserveFraction * q :=
    mul_nonneg boundaryReserveFraction_pos.le (Nat.cast_nonneg q)
  have hρ := mul_le_mul_of_nonneg_right boundaryEdgeFraction_le_one hρq
  nlinarith only [h', hρ, boundary_multiplicity_margin hμ hD]

theorem boundary_pairing_largest_class {I : Type} (R : Finset I) (pairing : I → Fin 3) :
    ∃ p : Fin 3, R.card ≤ 3 * (R.filter fun c => pairing c = p).card := by
  have ht : R.card = ∑ p : Fin 3, (R.filter fun c => pairing c = p).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  by_contra! hn
  rw [Fin.sum_univ_three] at ht
  have h₀ := hn 0
  have h₁ := hn 1
  have h₂ := hn 2
  omega

/-- Choose the locked record requirements before the odd-label pairing is
computed. Every later subcollection of at least a third of the retained
colours satisfies the same reserve and unlocked-entry estimates. -/
theorem prepare_boundary_record_colours {I L : Type} [Fintype L] [DecidableEq L] [DecidableEq I]
    {q μ : ℕ} (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (records : Finset I) (record : I → Finset L)
    (hhalf : (q : ℚ) / 2 ≤ records.card)
    (hsize : ∀ c ∈ records, (record c).card ≤ boundaryRecordLimit)
    (discarded : Finset L → Finset I)
    (hloss : ∀ A : Finset L, A.card ≤ boundaryRecordLimit →
      ((discarded A).card : ℚ) ≤ (μ : ℚ) * (boundaryRecordLimit : ℚ)^2) :
    ∃ A : Finset L, A.card ≤ boundaryRecordLimit ∧
      let core := recordSupport records record A
      let retained := core \ discarded A
      (5 : ℚ) * core.card / 8 ≤ retained.card ∧
        3 * boundaryReserveFraction * (q : ℚ) ≤ retained.card ∧
        ∀ chosen : Finset I, chosen ⊆ retained → retained.card ≤ 3 * chosen.card →
          boundaryReserveFraction * (q : ℚ) ≤ chosen.card ∧
            ∀ (X : Finset L), Disjoint A X → X.card ≤ 5 →
              ((chosen.filter fun c => ¬ Disjoint X (record c)).card : ℚ) ≤
                3 * boundarySwitchWeight * (chosen.card : ℚ) := by
  let β : ℚ := 8 / boundarySwitchWeight
  have hβ : 1 ≤ β := by norm_num [β, boundarySwitchWeight]
  have hq : (0 : ℚ) < q := (by norm_num : (0 : ℚ) < 720).trans (budget_gt_720 hμ hD)
  have hne : records.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0 : ℚ) < records.card by linarith))
  obtain ⟨A, hA, hcore, hnew⟩ := record_support_maximizer records hne record
    boundaryRecordLimit hsize β hβ
  let core := recordSupport records record A
  let retained := core \ discarded A
  have hscale : (q : ℚ) / 2 ≤ β ^ boundaryRecordLimit * (core.card : ℚ) := hhalf.trans hcore
  have hp : (0 : ℚ) ≤ (boundarySwitchWeight / 10) ^ boundaryRecordLimit :=
    pow_nonneg (by norm_num [boundarySwitchWeight]) _
  have hmul := mul_le_mul_of_nonneg_left hscale hp
  have hcomp := mul_le_mul_of_nonneg_right power_comparison_for_records
    (show (0 : ℚ) ≤ core.card by positivity)
  have hρ : (boundarySwitchWeight / 10) ^ boundaryRecordLimit = 6 * boundaryReserveFraction := by
    unfold boundaryReserveFraction
    ring
  have hcoreLower : 3 * boundaryReserveFraction * (q : ℚ) ≤ (5 : ℚ) * core.card / 8 := by
    change (boundarySwitchWeight / 10) ^ boundaryRecordLimit * ((q : ℚ) / 2) ≤
      (boundarySwitchWeight / 10) ^ boundaryRecordLimit * (β ^ boundaryRecordLimit * core.card) at hmul
    dsimp [β] at hmul
    rw [hρ] at hmul
    have hmul' :
        3 * boundaryReserveFraction * (q : ℚ) ≤
          ((boundarySwitchWeight / 10) ^ boundaryRecordLimit * (8 / boundarySwitchWeight) ^ boundaryRecordLimit) *
            core.card := by
      rw [hρ]
      nlinarith only [hmul]
    linarith only [hmul', hcomp]
  have hdiscard : ((discarded A).card : ℚ) ≤ boundaryReserveFraction * (q : ℚ) / 10^9 :=
    (hloss A hA).trans (boundary_locked_cost hμ hD)
  have hcut : core.card ≤ retained.card + (discarded A).card :=
    (by
      have hsum := card_sdiff_add_card_inter core (discarded A)
      have hinter : (core ∩ discarded A).card ≤ (discarded A).card :=
        card_le_card inter_subset_right
      dsimp [retained]
      omega)
  have hcutQ : (core.card : ℚ) ≤ retained.card + (discarded A).card := by exact_mod_cast hcut
  have hleft : (5 : ℚ) * core.card / 8 ≤ retained.card := by
    have hρq : (0 : ℚ) ≤ boundaryReserveFraction * q :=
      mul_nonneg boundaryReserveFraction_pos.le (Nat.cast_nonneg q)
    linarith only [hcoreLower, hdiscard, hcutQ, hρq]
  refine ⟨A, hA, hleft, hcoreLower.trans hleft, ?_⟩
  intro chosen hchosen hp'
  have hpair : (retained.card : ℚ) ≤ 3 * chosen.card := by exact_mod_cast hp'
  refine ⟨by linarith only [hcoreLower, hleft, hpair], ?_⟩
  intro X hX hXcard
  have hbad := record_unlocked_bad_count records record A X β (by linarith) hX hnew
  let allBad := core.filter (fun c => ¬ Disjoint X (record c))
  have hsub : chosen.filter (fun c => ¬ Disjoint X (record c)) ⊆ allBad := by
    intro c hc
    obtain ⟨hc, hbad⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨(mem_sdiff.mp (hchosen hc)).1, hbad⟩
  have hsubQ : ((chosen.filter fun c => ¬ Disjoint X (record c)).card : ℚ) ≤ allBad.card := by
    exact_mod_cast card_le_card hsub
  have hCX : (X.card : ℚ) ≤ 5 := by exact_mod_cast hXcard
  have hbound := mul_le_mul_of_nonneg_right hCX (show (0 : ℚ) ≤ core.card by positivity)
  change β * (allBad.card : ℚ) ≤ (X.card : ℚ) * core.card at hbad
  norm_num [β, boundarySwitchWeight] at hbad ⊢
  linarith only [hbad, hbound, hsubQ, hleft, hpair]

/-- A preassigned partition into at most three classes is a special case of
the two-stage reserve selection. -/
theorem select_boundary_record_colours {I L : Type} [Fintype L] [DecidableEq L] [DecidableEq I]
    {q μ : ℕ} (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (records : Finset I) (record : I → Finset L)
    (hhalf : (q : ℚ) / 2 ≤ records.card)
    (hsize : ∀ c ∈ records, (record c).card ≤ boundaryRecordLimit)
    (discarded : Finset L → Finset I)
    (hloss : ∀ A : Finset L, A.card ≤ boundaryRecordLimit →
      ((discarded A).card : ℚ) ≤ (μ : ℚ) * (boundaryRecordLimit : ℚ)^2)
    (pairing : I → Fin 3) :
    ∃ A : Finset L, A.card ≤ boundaryRecordLimit ∧
      let core := recordSupport records record A
      let retained := core \ discarded A
      (5 : ℚ) * core.card / 8 ≤ retained.card ∧
        3 * boundaryReserveFraction * (q : ℚ) ≤ retained.card ∧
        ∃ p : Fin 3,
          let chosen := retained.filter (fun c => pairing c = p)
          boundaryReserveFraction * (q : ℚ) ≤ chosen.card ∧
            ∀ (X : Finset L), Disjoint A X → X.card ≤ 5 →
              ((chosen.filter fun c => ¬ Disjoint X (record c)).card : ℚ) ≤
                3 * boundarySwitchWeight * (chosen.card : ℚ) := by
  obtain ⟨A, hA, hleft, hretained, hselect⟩ :=
    prepare_boundary_record_colours hμ hD records record hhalf hsize discarded hloss
  let retained := recordSupport records record A \ discarded A
  obtain ⟨p, hp⟩ := boundary_pairing_largest_class retained pairing
  refine ⟨A, hA, hleft, hretained, p, ?_⟩
  exact hselect _ (filter_subset _ _) hp

end Stiebitz
