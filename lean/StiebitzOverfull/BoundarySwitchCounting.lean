import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace Stiebitz

open Finset
open scoped BigOperators

variable {U P L : Type} [Fintype U] [Fintype P] [Fintype L] [DecidableEq U] [DecidableEq L]

omit [Fintype L] [DecidableEq U] [DecidableEq L] in
/-- Double counting finds a single auxiliary choice that is successful at
more than the prescribed number of exceptional vertices. -/
theorem auxiliary_average (good : U → P → Prop) [DecidableRel good] (bound : ℕ)
    (h : Fintype.card P * bound < ∑ u : U, (univ.filter (good u)).card) :
    ∃ p : P, bound < (univ.filter (fun u => good u p)).card := by
  classical
  have heq : (∑ u : U, (univ.filter (good u)).card) = ∑ p : P, (univ.filter (fun u => good u p)).card := by
    simp only [card_filter]
    rw [sum_comm]
  by_contra! hn
  have hs : ∑ p : P, (univ.filter (fun u => good u p)).card ≤ Fintype.card P * bound := by
    calc
      _ ≤ ∑ _p : P, bound := sum_le_sum (fun p _ => hn p)
      _ = _ := by simp
  exact (not_le_of_gt h) (heq ▸ hs)

omit [Fintype U] [Fintype P] [DecidableEq U] in
/-- If the total has more than `s` elements per possible label, then one
label has more than `s` elements. Applied to ordered pairs of ending labels. -/
theorem exists_large_label_fibre (W : Finset U) (label : U → L) (s : ℕ)
    (h : Fintype.card L * s < W.card) :
    ∃ l : L, s < (W.filter (fun u => label u = l)).card := by
  classical
  have hs : W.card = ∑ l : L, (W.filter (fun u => label u = l)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  by_contra! hn
  have hle : ∑ l : L, (W.filter (fun u => label u = l)).card ≤ Fintype.card L * s := by
    calc
      _ ≤ ∑ _l : L, s := sum_le_sum (fun l _ => hn l)
      _ = _ := by simp
  exact (not_le_of_gt h) (hs.trans_le hle)

omit [DecidableEq U] in
/-- The counting part of the adjacent-label switch. If every successful
vertex excludes at most three vertices including itself, there is one
auxiliary choice and two distinct successful vertices with the same two
ending labels, with the second outside the first's forbidden footprint. -/
theorem auxiliary_switch_pair (good : U → P → Prop) [DecidableRel good]
    (endLabels : P → U → L × L) (footprint : P → U → Finset U)
    (hcount : Fintype.card P * (3 * Fintype.card L ^ 2) < ∑ u : U, (univ.filter (good u)).card)
    (hfoot : ∀ p u, good u p → u ∈ footprint p u ∧ (footprint p u).card ≤ 3) :
    ∃ p : P, ∃ u v : U, u ≠ v ∧ good u p ∧ good v p ∧
      endLabels p u = endLabels p v ∧ v ∉ footprint p u := by
  classical
  obtain ⟨p, hp⟩ := auxiliary_average good (3 * Fintype.card L ^ 2) hcount
  let W := univ.filter (fun u => good u p)
  have hW : Fintype.card (L × L) * 3 < W.card := by
    rw [Fintype.card_prod, show Fintype.card L * Fintype.card L * 3 = 3 * Fintype.card L ^ 2 by ring]
    exact hp
  obtain ⟨l, hl⟩ := exists_large_label_fibre W (endLabels p) 3 hW
  let K := W.filter (fun u => endLabels p u = l)
  have hK : 3 < K.card := hl
  have hn : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hn
  obtain ⟨huW, huEnd⟩ := mem_filter.mp hu
  have huGood := (mem_filter.mp huW).2
  obtain ⟨huFoot, hFoot⟩ := hfoot p u huGood
  have hsub : ¬ K ⊆ footprint p u := by
    intro H
    have hb := card_le_card H
    omega
  obtain ⟨v, hv, hnot⟩ := not_subset.mp hsub
  obtain ⟨hvW, hvEnd⟩ := mem_filter.mp hv
  have hvGood := (mem_filter.mp hvW).2
  exact ⟨p, u, v, fun he => hnot (he ▸ huFoot), huGood, hvGood, huEnd.trans hvEnd.symm, hnot⟩

end Stiebitz
