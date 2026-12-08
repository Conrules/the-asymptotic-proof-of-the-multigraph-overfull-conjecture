import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

namespace Stiebitz

open Finset
open scoped BigOperators

section ParentFlow

variable {V : Type} [DecidableEq V]

/-- The net flow from a vertex towards its parent, minus the flows coming
from its children. Each nonroot vertex stores the flow on its parent edge. -/
def parentDivergence (S : Finset V) (parent : V → V) (flow : V → ℤ) (v : V) : ℤ :=
  flow v - ∑ w ∈ S, if parent w = v then flow w else 0

/-- On a finite rooted tree, an even set of terminals admits a flow using
each parent edge at most once, with net divergence `±1` at a terminal and
zero elsewhere. The proof removes a leaf and toggles its parent's mark. -/
theorem exists_parent_flow (S : Finset V) (parent : V → V) (depth : V → ℕ) (r : V)
    (hr : r ∈ S) (hrp : parent r = r)
    (hstep : ∀ v ∈ S, v ≠ r → parent v ∈ S ∧ depth (parent v) < depth v)
    (mark : V → Bool) (heven : Even (S.filter (fun v => mark v)).card) :
    ∃ flow : V → ℤ, flow r = 0 ∧ ∀ v ∈ S,
      |flow v| ≤ 1 ∧ (if mark v then |parentDivergence S parent flow v| = 1
        else parentDivergence S parent flow v = 0) := by
  classical
  induction S using Finset.strongInductionOn generalizing mark with
  | _ S ih =>
    by_cases hex : (S.erase r).Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (S.erase r) depth hex
      obtain ⟨har, haS⟩ := mem_erase.mp ha
      let b := parent a
      have hbS : b ∈ S := (hstep a haS har).1
      have hba : b ≠ a := by
        intro h
        have hl := (hstep a haS har).2
        change depth b < depth a at hl
        exact (Nat.lt_irrefl _) (h ▸ hl)
      have hchild (v : V) (hv : v ∈ S) : parent v ≠ a := by
        intro he
        by_cases hvr : v = r
        · subst v
          exact har (he.symm.trans hrp)
        have hd := (hstep v hv hvr).2
        have hle := hmax v (mem_erase.mpr ⟨hvr, hv⟩)
        rw [he] at hd
        omega
      let T := S.erase a
      have hrT : r ∈ T := mem_erase.mpr ⟨har.symm, hr⟩
      have hbT : b ∈ T := mem_erase.mpr ⟨hba, hbS⟩
      have haT : a ∉ T := notMem_erase _ _
      have hsplit : insert a T = S := insert_erase haS
      have hne : T ⊂ S := erase_ssubset haS
      have hstep' (v : V) (hv : v ∈ T) (hn : v ≠ r) :
          parent v ∈ T ∧ depth (parent v) < depth v := by
        have hvS := (mem_erase.mp hv).2
        obtain ⟨h₁, h₂⟩ := hstep v hvS hn
        exact ⟨mem_erase.mpr ⟨hchild v hvS, h₁⟩, h₂⟩
      let mark' (v : V) := if v = b then Bool.xor (mark v) (mark a) else mark v
      let U := T.erase b
      have hbU : b ∉ U := notMem_erase _ _
      have hsplit' : insert b U = T := insert_erase hbT
      have hfiltered : U.filter (fun v => mark' v) = U.filter (fun v => mark v) := by
        apply filter_congr
        intro v hv
        simp [mark', (mem_erase.mp hv).1]
      have hcount (P : Finset V) (v : V) (m : V → Bool) (h : v ∉ P) :
          ((insert v P).filter (fun x => m x)).card =
            (P.filter (fun x => m x)).card + if m v then 1 else 0 := by
        rw [card_filter, sum_insert h, ← card_filter, Nat.add_comm]
      have hOld : (S.filter (fun v => mark v)).card =
          (U.filter (fun v => mark v)).card + (if mark b then 1 else 0) + (if mark a then 1 else 0) := by
        rw [← hsplit, hcount _ _ _ haT, ← hsplit', hcount _ _ _ hbU]
      have hNew : (T.filter (fun v => mark' v)).card =
          (U.filter (fun v => mark v)).card + if mark' b then 1 else 0 := by
        rw [← hsplit', hcount _ _ _ hbU, hfiltered]
      have heven' : Even (T.filter (fun v => mark' v)).card := by
        rw [hNew]
        rw [hOld] at heven
        rw [Nat.even_iff] at heven ⊢
        cases ha' : mark a <;> cases hb' : mark b <;> simp [mark', ha', hb', Bool.xor] at heven ⊢ <;> omega
      obtain ⟨flow, hzero, hflow⟩ := ih T hne hrT hstep' mark' heven'
      let c := if mark a then (if mark b then 1 else parentDivergence T parent flow b) else 0
      let flow' (v : V) := if v = a then c else flow v
      have hmarkb := (hflow b hbT).2
      have hc : |c| ≤ 1 := by
        cases ha' : mark a <;> cases hb' : mark b <;>
          simp [c, mark', ha', hb', Bool.xor] at hmarkb ⊢
        exact hmarkb.le
      have hdivA : parentDivergence S parent flow' a = c := by
        unfold parentDivergence
        simp only [flow', ↓reduceIte]
        have hs : (∑ w ∈ S, if parent w = a then flow' w else 0) = 0 := by
          apply sum_eq_zero
          intro w hw
          simp [hchild w hw]
        simpa only [flow', sub_zero] using congrArg (c - ·) hs
      have hdivT (v : V) (hv : v ∈ T) :
          parentDivergence S parent flow' v = parentDivergence T parent flow v - (if v = b then c else 0) := by
        have hva := (mem_erase.mp hv).1
        have hsum : (∑ w ∈ T, if parent w = v then flow' w else 0) =
            ∑ w ∈ T, if parent w = v then flow w else 0 := by
          apply sum_congr rfl
          intro w hw
          simp [flow', (mem_erase.mp hw).1]
        unfold parentDivergence
        rw [← hsplit, sum_insert haT, hsum]
        simp [flow', hva.symm, ← show parent a = b from rfl, eq_comm, sub_sub, add_comm]
      refine ⟨flow', by simpa [flow', har.symm] using hzero, ?_⟩
      intro v hv
      by_cases hva : v = a
      · subst v
        refine ⟨by simpa [flow'] using hc, ?_⟩
        rw [hdivA]
        cases ha' : mark a <;> cases hb' : mark b <;>
          simp [c, mark', ha', hb', Bool.xor] at hmarkb ⊢
        exact hmarkb
      · have hvT : v ∈ T := mem_erase.mpr ⟨hva, hv⟩
        refine ⟨by simpa [flow', hva] using (hflow v hvT).1, ?_⟩
        rw [hdivT v hvT]
        by_cases hvb : v = b
        · subst v
          cases ha' : mark a <;> cases hb' : mark b <;>
            simp [c, mark', ha', hb', Bool.xor] at hmarkb ⊢ <;>
            first | (rw [hmarkb]; norm_num) | omega
        · simpa [mark', hvb] using (hflow v hvT).2
    · have hS : S = {r} := by
        ext v
        simp only [mem_singleton]
        refine ⟨fun hv => ?_, fun h => h.symm ▸ hr⟩
        by_contra hv'
        exact hex ⟨v, mem_erase.mpr ⟨hv', hv⟩⟩
      have hmark : mark r = false := by
        by_contra h
        have ht : mark r = true := by cases hh : mark r <;> simp_all
        rw [hS, filter_singleton, if_pos ht, card_singleton] at heven
        norm_num at heven
      refine ⟨fun _ => 0, rfl, ?_⟩
      intro v hv
      have hv' : v = r := by simpa [hS] using hv
      subst v
      simp [hmark, parentDivergence]

end ParentFlow

section Flux

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Summing divergences in a set cancels all flows on edges whose parent
and child are both in the set. -/
theorem sum_parentDivergence_univ (S : Finset V) (parent : V → V) (flow : V → ℤ) :
    ∑ v ∈ S, parentDivergence univ parent flow v =
      ∑ v : V, ((if v ∈ S then flow v else 0) - (if parent v ∈ S then flow v else 0)) := by
  classical
  have hleft : ∑ v ∈ S, flow v = ∑ v : V, if v ∈ S then flow v else 0 := by
    rw [← sum_filter]
    congr 1
    ext v
    simp
  have hright : (∑ v ∈ S, ∑ w : V, if parent w = v then flow w else 0) =
      ∑ w : V, if parent w ∈ S then flow w else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    simp
  simp only [parentDivergence, sum_sub_distrib]
  rw [hleft, hright]

theorem sum_parentDivergence_eq_zero (parent : V → V) (flow : V → ℤ) :
    ∑ v : V, parentDivergence univ parent flow v = 0 := by
  rw [sum_parentDivergence_univ]
  simp

end Flux

end Stiebitz
