import StiebitzOverfull.CompletionConstruction

/-!
# Internal degree supply for the fresh vertices

After the old slots have been placed, the residual fresh degrees have even
total. An optional extra vertex is first assigned its edges as uniformly as
possible, with the larger shares going to the larger demands.
-/

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V W E : Type} [Fintype V] [Fintype W] [Fintype E] [DecidableEq V]

/-- The total remaining degree over the fresh vertices is even. -/
theorem freshDemand_even (F : Multigraph V E) (x : V → W → ℕ) {q : ℕ}
    (hF : F.maxDegree ≤ q) (hrow : ∀ v, ∑ w, x v w = q - F.degree v)
    (hloads : ∀ w, ∑ v, x v w ≤ q) (heven : Even (Fintype.card V + Fintype.card W)) :
    Even (∑ w : W, (q - ∑ v : V, x v w)) := by
  have hsumOld : (∑ v : V, ∑ w : W, x v w) + 2 * Fintype.card E = q * Fintype.card V := by
    rw [← F.sum_degree_eq_twice_edge_card, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _v : V, q := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hrow, Nat.sub_add_cancel ((F.maxDegree_le_iff _).mp hF v)]
      _ = _ := by simp [Nat.mul_comm]
  have hsumNew : (∑ w : W, (q - ∑ v : V, x v w)) + (∑ w : W, ∑ v : V, x v w) =
      q * Fintype.card W := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _w : W, q := Finset.sum_congr rfl (fun w _ => Nat.sub_add_cancel (hloads w))
      _ = _ := by simp [Nat.mul_comm]
  rw [Finset.sum_comm] at hsumOld
  obtain ⟨k, hk⟩ := heven
  have hqk : q * Fintype.card V + q * Fintype.card W = q * k + q * k := by
    simpa only [Nat.mul_add] using congrArg (q * ·) hk
  refine ⟨(∑ w : W, (q - ∑ v : V, x v w)) / 2, ?_⟩
  omega

variable [DecidableEq W]

/-- A prescribed number of the highest-demand vertices can be chosen. -/
theorem exists_largest_demand_set (d : W → ℕ) (C r : ℕ) (hC : ∀ w, d w ≤ C)
    (hr : r ≤ Fintype.card W) :
    ∃ S : Finset W, S.card = r ∧ ∀ u ∈ S, ∀ v ∉ S, d v ≤ d u := by
  classical
  let cost (S : Finset W) := ∑ w ∈ S, (C - d w)
  let P (k : ℕ) := ∃ S : Finset W, S.card = r ∧ cost S = k
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset W)) (by simpa using hr)
  have hP : ∃ k, P k := ⟨cost T, T, hT, rfl⟩
  obtain ⟨S, hsize, hmin⟩ := Nat.find_spec hP
  refine ⟨S, hsize, ?_⟩
  intro u hu v hv
  by_contra hbad
  have hlt : d u < d v := Nat.lt_of_not_ge hbad
  have hnot : v ∉ S.erase u := fun h => hv (Finset.mem_of_mem_erase h)
  let T' := insert v (S.erase u)
  have hcard : T'.card = r := by
    rw [show T' = insert v (S.erase u) from rfl, Finset.card_insert_of_notMem hnot,
      Finset.card_erase_add_one hu, hsize]
  have hcost : cost T' = (∑ w ∈ S.erase u, (C - d w)) + (C - d v) := by
    unfold cost T'
    rw [Finset.sum_insert hnot, add_comm]
  have hold : cost S = (∑ w ∈ S.erase u, (C - d w)) + (C - d u) :=
    (Finset.sum_erase_add _ _ hu).symm
  have hdec : cost T' < cost S := by
    rw [hcost, hold]
    have := hC v
    omega
  have hmin' := Nat.find_min' hP ⟨T', hcard, rfl⟩
  exact hdec.not_ge (hmin ▸ hmin')

/-- Distribute the reserved vertex's degree in almost equal shares while
leaving the other degree demands balanced. -/
theorem exists_balanced_reserved_shares (d : W → ℕ) (q μ C : ℕ)
    (hW : 0 < Fintype.card W) (hC : ∀ w, d w ≤ C)
    (hbal : ∀ u v, d u ≤ d v + 1) (hlow : ∀ w, q / Fintype.card W + 1 ≤ d w)
    (hdiv : q / Fintype.card W + 1 ≤ μ) :
    ∃ z : W → ℕ, (∑ w, z w) = q ∧ (∀ w, z w ≤ μ ∧ z w ≤ d w) ∧
      (∀ u v, d u - z u ≤ (d v - z v) + 1) := by
  let t := Fintype.card W
  have hrem : q % t ≤ Fintype.card W := (Nat.mod_lt q hW).le
  obtain ⟨S, hS, hhighest⟩ := exists_largest_demand_set d C (q % t) hC hrem
  let z (w : W) := q / t + if w ∈ S then 1 else 0
  have hsum : ∑ w : W, z w = q := by
    unfold z
    rw [Finset.sum_add_distrib]
    have hone : (∑ w : W, if w ∈ S then (1 : ℕ) else 0) = S.card := by
      rw [← Finset.card_filter]
      simp
    rw [hone, hS]
    simpa [t, add_comm] using (Nat.mod_add_div q t)
  have hz (w : W) : z w ≤ q / t + 1 := by
    unfold z
    split <;> omega
  refine ⟨z, hsum, fun w => ⟨(hz w).trans hdiv, (hz w).trans (hlow w)⟩, ?_⟩
  intro u v
  have hub := hlow u
  have hvb := hlow v
  have huv := hbal u v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [z, hu, hv, ↓reduceIte, add_zero]
  · omega
  · omega
  · have h := hhighest v hv u hu
    omega
  · omega

private def edgeless (T : Type) : Multigraph T Empty where
  tail := Empty.elim
  head := Empty.elim
  loopless e := nomatch e

/-- Realize internal demands with one reserved fresh vertex of degree `q`.
The edges of that vertex are allocated before the balanced realization. -/
theorem exists_reserved_fresh_internal (d : W → ℕ) (q μ : ℕ)
    (hW : 0 < Fintype.card W) (hcap : ∀ w, d w ≤ μ * (Fintype.card W - 1))
    (hbal : ∀ u v, d u ≤ d v + 1) (hlow : ∀ w, q / Fintype.card W + 1 ≤ d w)
    (hdiv : q / Fintype.card W + 1 ≤ μ) (heven : Even (q + ∑ w : W, d w)) :
    ∃ z : W → ℕ, ∃ s : Finset (CapacityEdge W μ),
      ∃ H : Multigraph (Unit ⊕ W) (CompletionEdge Empty ↥s (fun _ : Unit => z)),
        H.degree (Sum.inl ()) = q ∧ (∀ w, H.degree (Sum.inr w) = d w) ∧ H.maxMultiplicity ≤ μ := by
  obtain ⟨z, hzsum, hzcap, hzbal⟩ := exists_balanced_reserved_shares d q μ
    (μ * (Fintype.card W - 1)) hW hcap hbal hlow hdiv
  let residual (w : W) := d w - z w
  have hresidual_sum : (∑ w : W, residual w) + q = ∑ w : W, d w := by
    rw [← hzsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => Nat.sub_add_cancel (hzcap w).2)
  have hresidual_even : Even (∑ w : W, residual w) := by
    obtain ⟨k, hk⟩ := heven
    refine ⟨(∑ w : W, residual w) / 2, ?_⟩
    omega
  obtain ⟨s, B, hBdeg, hBcap⟩ := exists_balanced_degree_realization μ residual hzbal
    (fun w => (Nat.sub_le _ _).trans (hcap w)) hresidual_even
  let A : Multigraph Unit Empty := edgeless Unit
  let H := A.joinWithSlots B (fun _ : Unit => z)
  have hAμ : A.maxMultiplicity ≤ μ := by
    apply (A.maxMultiplicity_le_iff _).mpr
    intro u v
    simp [multiplicity, edgesBetween]
  have hBμ : B.maxMultiplicity ≤ μ := (B.maxMultiplicity_le_iff _).mpr hBcap
  refine ⟨z, s, H, ?_, ?_, A.joinWithSlots_maxMultiplicity_le B _ hAμ hBμ (fun _ w => (hzcap w).1)⟩
  · rw [show H.degree (Sum.inl ()) = A.degree () + ∑ w : W, z w from
        A.joinWithSlots_degree_old B _ (), hzsum]
    simp [degree, incidentEdges]
  · intro w
    rw [show H.degree (Sum.inr w) = B.degree w + ∑ _ : Unit, z w from
        A.joinWithSlots_degree_fresh B _ w, hBdeg w]
    simpa [residual] using Nat.sub_add_cancel (hzcap w).2

omit [Fintype W] [DecidableEq W] in
private theorem twice_inside_le_of_maxDegree (F : Multigraph V E) {q : ℕ}
    (hF : F.maxDegree ≤ q) (S : Finset V) : 2 * (F.insideEdges S).card ≤ q * S.card := by
  have h := F.sum_degree_eq_twice_inside_add_cut S
  have hupper : (∑ v ∈ S, F.degree v) ≤ q * S.card := calc
    _ ≤ ∑ _v ∈ S, q := Finset.sum_le_sum (fun v _ => (F.maxDegree_le_iff _).mp hF v)
    _ = _ := by simp [Nat.mul_comm]
  omega

/-- Fill the ordinary fresh degrees and the optional extra parity vertex once
the cyclic slot assignment and the padding constants are known. -/
theorem _root_.Stiebitz.freshSupply_theorem : FreshSupplyTheorem := by
  intro V E _ _ _ F q μ P hF hμ hD
  let r := P.half
  let c := P.loadCap
  let A := P.slots
  let W := Fin r ⊕ Fin r
  let t := r + r
  have hr : 0 < r := P.half_pos
  have hc : 4 * c ≤ q + 20 * μ := P.load_small
  have hpad : q + 2 * μ ≤ μ * t := P.lower
  have heven : Even (F.order + t + F.order % 2) := P.even_order
  have hWcard : Fintype.card W = t := by simp [W, t]
  have htpos : 0 < t := by dsimp [t]; omega
  have hcq : c ≤ q := by omega
  have hqcap : q ≤ μ * (t - 1) := by
    have hμt : μ * t = μ * (t - 1) + μ := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  let d (w : W) := q - ∑ v : V, A.copies v w
  have hd_cap (w : W) : d w ≤ μ * (Fintype.card W - 1) :=
    (Nat.sub_le _ _).trans (by simpa only [hWcard] using hqcap)
  have hd_bal (u v : W) : d u ≤ d v + 1 := by
    have h := A.balanced v u
    have hu := A.load u
    have hv := A.load v
    dsimp [d]
    omega
  rcases Nat.mod_two_eq_zero_or_one F.order with hp | hp
  · have he : Even (Fintype.card V + Fintype.card W) := by
      rw [hp, Nat.add_zero] at heven
      simpa only [hWcard, order] using heven
    have hd_even : Even (∑ w : W, d w) := freshDemand_even F A.copies hF A.row
      (fun w => (A.load w).trans hcq) he
    obtain ⟨s, H, hHdeg, hHcap⟩ := exists_balanced_degree_realization μ d hd_bal hd_cap hd_even
    exact ⟨{
      vertices := W
      copies := ↥s
      graph := H
      slots := A.copies
      row := A.row
      cap := A.cap
      load := A.load
      safe := A.safe
      demand := hHdeg
      multiplicity_bound := (H.maxMultiplicity_le_iff _).mpr hHcap
      size := by rw [hWcard, hp, Nat.add_zero]
    }⟩
  · let x (v : V) : Unit ⊕ W → ℕ := Sum.elim (fun _ => 0) (A.copies v)
    have hWcard' : Fintype.card (Unit ⊕ W) = t + 1 := by simp [hWcard, Nat.add_comm]
    have he : Even (Fintype.card V + Fintype.card (Unit ⊕ W)) := by
      rw [hp, Nat.add_assoc] at heven
      simpa only [hWcard', order] using heven
    have hxrow (v : V) : (∑ w : Unit ⊕ W, x v w) = q - F.degree v := by
      rw [Fintype.sum_sum_type]
      change (∑ _ : Unit, (0 : ℕ)) + (∑ w : W, A.copies v w) = _
      simpa only [Finset.sum_const_zero, zero_add] using A.row v
    have hxload (w : Unit ⊕ W) : (∑ v : V, x v w) ≤ c := by
      cases w with
      | inl u => simp [x]
      | inr w => exact A.load w
    have hxcap (v : V) (w : Unit ⊕ W) : x v w ≤ μ := by
      cases w with
      | inl u => simp [x]
      | inr w => exact A.cap v w
    have hxsafe (S : Finset V) (hS : Even S.card) (w : Unit ⊕ W) :
        2 * (F.insideEdges S).card + 2 * (∑ v ∈ S, x v w) ≤ q * S.card := by
      cases w with
      | inl u => simpa [x] using twice_inside_le_of_maxDegree F hF S
      | inr w => exact A.safe S hS w
    have hd_even : Even (q + ∑ w : W, d w) := by
      simpa [Fintype.sum_sum_type, x, d] using freshDemand_even F x hF hxrow
        (fun w => (hxload w).trans hcq) he
    have hdiv : q / Fintype.card W + 1 ≤ μ := by
      rw [hWcard]
      have hd' : q / t < μ := (Nat.div_lt_iff_lt_mul htpos).mpr (by omega)
      omega
    have hlow (w : W) : q / Fintype.card W + 1 ≤ d w := by
      dsimp [d]
      have hwl := A.load w
      omega
    obtain ⟨z, s, H, hHroot, hHdeg, hHμ⟩ := exists_reserved_fresh_internal d q μ
      (by simpa only [hWcard] using htpos) hd_cap hd_bal hlow hdiv hd_even
    have hH (w : Unit ⊕ W) : H.degree w = q - ∑ v : V, x v w := by
      cases w with
      | inl u => cases u; simpa [x] using hHroot
      | inr w => exact hHdeg w
    exact ⟨{
      vertices := Unit ⊕ W
      copies := CompletionEdge Empty ↥s (fun _ : Unit => z)
      graph := H
      slots := x
      row := hxrow
      cap := hxcap
      load := hxload
      safe := hxsafe
      demand := hH
      multiplicity_bound := hHμ
      size := by rw [hWcard', hp]
    }⟩

end Stiebitz.Multigraph
