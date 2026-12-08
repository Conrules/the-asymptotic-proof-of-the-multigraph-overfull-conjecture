import Upstream.BoundaryAmbientSlackTransfer
import Upstream.BoundaryAmbientDonor
import Upstream.BoundaryAuxiliaryInventory
import Overfull.FiveExceptionalSizes

/-! The smallest original shore and the physical endpoint set used by the
zero-auxiliary ambient donor. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

open Overfull ContractCircuit ColorCircuits BoundaryAugment FiveInventory
open private hit_info from Overfull.FiveExceptionalSizes

section Marked

variable {V E : Type} [DecidableEq V] (G : Multigraph V E)

theorem boundaryCircuit_exceptional_marks (assigned : V → Fin 5) (res : Finset E)
    (X : FiveActual.Exceptional (G.boundaryCircuitSystem assigned) res)
    (cross : ∀ e ∈ res, assigned (G.tail e) ≠ assigned (G.head e)) (ℓ : Fin 5) :
    ∃ Y : Finset V, Y.card ≤ 3 ∧ (∀ w ∈ Y, assigned w = ℓ) ∧
      ∀ e ∈ res, ∀ w, assigned w = ℓ → G.Incides w e → w ∈ Y := by
  let A := G.boundaryCircuitSystem assigned
  let Y := (res.filter (FiveActual.incident A ℓ)).image (FiveActual.partAt A ℓ)
  have loopless : ∀ e ∈ res, (A.left e).1 ≠ (A.right e).1 := cross
  refine ⟨Y, ?_, ?_, ?_⟩
  · simpa [Y, A] using X.at_most_three loopless (X.order.symm ℓ) id
  · intro w hw
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    have he' := (mem_filter.mp he).2
    change assigned (G.tail e) = ℓ ∨ assigned (G.head e) = ℓ at he'
    by_cases yes : assigned (G.tail e) = ℓ
    · simp [FiveActual.partAt, A, boundaryCircuitSystem, yes]
    · simpa [FiveActual.partAt, A, boundaryCircuitSystem, yes] using he'.resolve_left yes
  · intro e he w hw hi
    have h : Hits A (ℓ, w) e := by
      have h := (G.boundaryCircuit_hits assigned w e).mpr hi
      simpa only [hw] using h
    obtain ⟨inc, point⟩ := hit_info loopless he h
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, inc⟩, point⟩

omit [DecidableEq V] in
theorem boundaryCircuit_exceptional_occupies (assigned : V → Fin 5) (res : Finset E)
    (X : FiveActual.Exceptional (G.boundaryCircuitSystem assigned) res)
    (cross : ∀ e ∈ res, assigned (G.tail e) ≠ assigned (G.head e)) (ℓ : Fin 5) :
    ∃ w : V, assigned w = ℓ := by
  let A := G.boundaryCircuitSystem assigned
  have loopless : ∀ e ∈ res, (A.left e).1 ≠ (A.right e).1 := cross
  have h : (res.filter (FiveActual.incident A ℓ)).card = 4 := by
    simpa only [Equiv.apply_symm_apply] using X.four_here loopless (X.order.symm ℓ)
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (res.filter (FiveActual.incident A ℓ)).card)
  rcases (mem_filter.mp he).2 with ht | hh
  · exact ⟨G.tail e, ht⟩
  · exact ⟨G.head e, hh⟩

end Marked

section Smallest

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (F : Multigraph V E) {q μ k : ℕ}

theorem boundaryAmbient_small_original_shore (seed : Finset V) (labels : V → Option (Fin k))
    (merge : Fin (k + 1) → Fin 5) (assigned : V → Fin 5)
    (hμ : 1 ≤ μ) (hm : F.maxMultiplicity ≤ μ) (dense : F.BoundaryBlocksDense q labels)
    (order : (F.order : ℚ) ≤ 5 * ((q : ℚ) / μ) + 19 / 4)
    (seedSize : ((q : ℚ) / μ) / 2 ≤ (seed.card : ℚ))
    (seedAssigned : ∀ v ∈ seed, assigned v = merge (Fin.last k))
    (blockAssigned : ∀ i v, labels v = some i → assigned v = merge i.castSucc)
    (represented : ∀ ℓ, ℓ = merge (Fin.last k) ∨
      ∃ i v, labels v = some i ∧ ℓ = merge i.castSucc) :
    ∃ ℓ : Fin 5, let X := (univ : Finset V).filter (fun v => assigned v = ℓ)
      ((q : ℚ) / μ) / 2 ≤ (X.card : ℚ) ∧ (X.card : ℚ) ≤ (q : ℚ) / μ + 19 / 20 := by
  let X (ℓ : Fin 5) := (univ : Finset V).filter (fun v => assigned v = ℓ)
  have sumX : (∑ ℓ : Fin 5, (X ℓ).card) = F.order := by
    have he := sum_card_fiberwise_eq_card_filter (univ : Finset V) (univ : Finset (Fin 5)) assigned
    simpa [X, Multigraph.order] using he
  have small : ∃ ℓ : Fin 5, ((X ℓ).card : ℚ) ≤ (q : ℚ) / μ + 19 / 20 := by
    by_contra! H
    have h : (∑ _ℓ : Fin 5, ((q : ℚ) / μ + 19 / 20)) < ∑ ℓ : Fin 5, ((X ℓ).card : ℚ) :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => H i)
    rw [← Nat.cast_sum, sumX] at h
    norm_num at h
    linarith
  obtain ⟨ℓ, hs⟩ := small
  refine ⟨ℓ, ?_, hs⟩
  rcases represented ℓ with eq | ⟨i, v, hv, eq⟩
  · exact seedSize.trans (by exact_mod_cast card_le_card (show seed ⊆ X ℓ from
      fun v hv => mem_filter.mpr ⟨mem_univ _, (seedAssigned v hv).trans eq.symm⟩))
  · let core := labelledBlock labels i
    have hcore : core ⊆ X ℓ := fun u hu => mem_filter.mpr
      ⟨mem_univ _, (blockAssigned i u (mem_filter.mp hu).2).trans eq.symm⟩
    have hv' : v ∈ core := mem_filter.mpr ⟨mem_univ _, hv⟩
    have low := dense i v hv'
    have upper : (F.onEdges (F.insideEdges core)).degree v ≤ μ * core.card := by
      have h := F.sum_multiplicity_le_of_mem hm hv'
      rw [F.onEdges_degree, ← F.induce_degree core ⟨v, hv'⟩, Multigraph.degree_eq_sum_multiplicity]
      simp_rw [F.induce_multiplicity]
      rw [core.sum_coe_sort]
      exact h.trans (Nat.mul_le_mul_left μ (Nat.sub_le _ _))
    have hupper : ((F.onEdges (F.insideEdges core)).degree v : ℚ) ≤ (μ : ℚ) * (X ℓ).card := by
      exact_mod_cast (upper.trans (Nat.mul_le_mul_left μ (card_le_card hcore)))
    have half : (q : ℚ) / 2 ≤ (1 - boundaryTolerance) * q := by
      nlinarith [mul_nonneg (sub_nonneg.mpr boundaryTolerance_lt_half.le) (Nat.cast_nonneg q : (0 : ℚ) ≤ q)]
    have hpos : (0 : ℚ) < μ := by exact_mod_cast (show 0 < μ by omega)
    rw [div_right_comm]
    apply (div_le_iff₀ hpos).mpr
    exact (half.trans low).trans (by simpa only [mul_comm] using hupper)

end Smallest

section EmptyAugmentation

variable {V E T : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype T]
  (G : Multigraph V E) {q : ℕ} (label : V → Fin 5) (real : Finset E)
  (pin : T → Bool → Fin 5)

/-- When no auxiliary type exists, lifting the positively slacked physical
shore into the augmented inventory leaves its marked edge count unchanged. -/
theorem boundaryAuxiliary_zero_donor_from_positive (noTypes : IsEmpty T)
    (cross : ∀ e ∈ real, label (G.tail e) ≠ label (G.head e))
    (positive : Function.Surjective label → ∃ ℓ : Fin 5,
      ∀ Y : Finset V, Y.card ≤ 3 → (∀ v ∈ Y, label v = ℓ) →
        let S := univ.filter (fun v => label v = ℓ)
        let B := G.cutEdges S ∩ real
        0 < (B.card : ℤ) - 2 * ((B.filter (fun e => G.tail e ∈ Y ∨ G.head e ∈ Y)).card : ℤ)) :
    let A := system (G.boundaryCircuitSystem label) pin q
    ∀ (res : Finset (AuxEdge E T q)) (cs : List (Circuit A)),
      bag A cs + res.val = (boundaryAugmentedCopies (T := T) real q).val →
      FiveActual.Exceptional A res → ∃ C ∈ cs, HasDecomposition A (res.val + C.edges) := by
  let H := G.boundaryAuxiliaryGraph T q
  let lab := boundaryAuxiliaryLabel label pin
  let copies := boundaryAugmentedCopies (T := T) real q
  let A := H.boundaryCircuitSystem lab
  have h : ∀ (res : Finset (AuxEdge E T q)) (cs : List (Circuit A)),
      bag A cs + res.val = copies.val →
      FiveActual.Exceptional A res → ∃ C ∈ cs, HasDecomposition A (res.val + C.edges) := by
    intro res cs hbag obstruction
    have allCross : ∀ e ∈ copies, lab (H.tail e) ≠ lab (H.head e) := by
      intro e he
      cases e with
      | inr e => exact (noTypes.false e.1).elim
      | inl e => exact cross e ((mem_boundaryAugmentedCopies_inl real q e).mp he)
    have resCross : ∀ e ∈ res, lab (H.tail e) ≠ lab (H.head e) := by
      intro e he
      apply allCross e
      change e ∈ copies.val
      rw [← hbag]
      exact Multiset.mem_add.mpr (Or.inr he)
    have onto : Function.Surjective label := by
      intro ℓ
      obtain ⟨w, hw⟩ := H.boundaryCircuit_exceptional_occupies lab res obstruction resCross ℓ
      cases w with
      | inl v => exact ⟨v, hw⟩
      | inr w => exact (noTypes.false w.1).elim
    obtain ⟨ℓ, slack⟩ := positive onto
    obtain ⟨Y', hY', hLab, marks⟩ := H.boundaryCircuit_exceptional_marks lab res obstruction resCross ℓ
    let Y := (univ : Finset V).filter (fun v => Sum.inl v ∈ Y')
    have hY : Y'.card = Y.card := by
      have heq : Y' = Y.map Function.Embedding.inl := by
        ext w
        cases w with
        | inl v => simp [Y, mem_map]
        | inr w => exact (noTypes.false w.1).elim
      rw [heq, card_map]
    have hy (v : V) (hv : v ∈ Y) : label v = ℓ := hLab (.inl v) (mem_filter.mp hv).2
    have hs := slack Y (hY ▸ hY') hy
    apply H.boundaryCircuit_donor_zeroAux lab copies res cs hbag obstruction allCross ℓ Y' marks
    let S := (univ : Finset V).filter (fun v => label v = ℓ)
    let B := G.cutEdges S ∩ real
    let SH := (univ : Finset (AuxPort V T)).filter (fun v => lab v = ℓ)
    let BH := H.cutEdges SH ∩ copies
    have same : BH = B.map Function.Embedding.inl := by
      ext e
      cases e with
      | inr e => exact (noTypes.false e.1).elim
      | inl e =>
        simp only [BH, B, mem_inter, mem_boundaryAugmentedCopies_inl, copies, mem_map,
          Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right]
        simp only [mem_cutEdges, SH, S, mem_filter, mem_univ, true_and]
        rfl
    have mark_same : (BH.filter (fun e => H.tail e ∈ Y' ∨ H.head e ∈ Y')) =
        (B.filter (fun e => G.tail e ∈ Y ∨ G.head e ∈ Y)).map Function.Embedding.inl := by
      rw [same]
      ext e
      cases e with
      | inr e => exact (noTypes.false e.1).elim
      | inl e =>
        simp [mem_map, H, boundaryAuxiliaryGraph, Y]
    change 0 < (BH.card : ℤ) - 2 * ((BH.filter (fun e => H.tail e ∈ Y' ∨ H.head e ∈ Y')).card : ℤ)
    rw [mark_same, same, card_map, card_map]
    exact hs
  change ∀ (res : Finset (AuxEdge E T q)) (cs : List (Circuit (system (G.boundaryCircuitSystem label) pin q))),
      bag (system (G.boundaryCircuitSystem label) pin q) cs + res.val = copies.val →
      FiveActual.Exceptional (system (G.boundaryCircuitSystem label) pin q) res →
      ∃ C ∈ cs, HasDecomposition (system (G.boundaryCircuitSystem label) pin q) (res.val + C.edges)
  unfold A H lab at h
  rw [G.boundaryAuxiliary_system] at h
  exact h

end EmptyAugmentation

section AmbientDonor

variable {V E T : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype T]
  (R : Multigraph V E) (copies : Finset E) {q μ k : ℕ} (seed : Finset V)

set_option maxHeartbeats 2400000 in
/-- Absorb the zero-type exception using the smallest occupied original
shore and the physical incidences of its exceptional system. -/
theorem boundaryFin_zero_donor (labels : V → Option (Fin k))
    (hOutside : ∀ v ∈ seed, labels v = none)
    (hμ : 1 ≤ μ) (hr : R.Regular q) (hm : R.maxMultiplicity ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hN : (R.order : ℚ) ≤ 5 * ((q : ℚ) / μ) + 19 / 4)
    (hS : ((q : ℚ) / μ) / 2 ≤ (seed.card : ℚ))
    (hDense : (R.onEdges copies).BoundaryBlocksDense q labels)
    (D : Finset ↥(((R.onEdges copies).withPrivateLeaves q seedᶜ).boundaryCopies
      (Sum.elim labels (fun _ => none))))
    (anchor : Fin (k + 1)) (merge : Fin (k + 1) → Fin 5)
    (assigned : (V ⊕ (R.onEdges copies).PrivateLeaves q seedᶜ) ⊕
      ↥(((R.onEdges copies).withPrivateLeaves q seedᶜ).boundaryCopies
        (Sum.elim labels (fun _ => none))) → Fin 5)
    (represented : ∀ w, assigned w = merge (Fin.last k) ∨
      ∃ i v, labels v = some i ∧ assigned w = merge i.castSucc)
    (pin : T → Bool → Fin 5) (noTypes : IsEmpty T) :
    let F := R.onEdges copies
    let O := seedᶜ
    let J := F.privateLeafBoundary q O labels
    let lab := F.boundaryFinLabel (q := q) O labels
    let H := J.privatizeEnds (J.boundaryDetachSide lab D)
    let det := J.boundaryBalanceLabels lab D anchor
    let real := univ.filter (fun e => assigned (H.tail e) ≠ assigned (H.head e))
    let A := system (H.boundaryCircuitSystem assigned) pin q
    (∀ e ∈ D, ∃ u i, lab u = none ∧ J.BoundaryLink lab u i e) →
    (∀ w i, det w = some i → assigned w = merge i) →
    ∀ (res : Finset _) (cs : List (Circuit A)),
      bag A cs + res.val = (boundaryAugmentedCopies (T := T) real q).val →
      FiveActual.Exceptional A res → ∃ C ∈ cs, HasDecomposition A (res.val + C.edges) := by
  let F := R.onEdges copies
  let O := seedᶜ
  let J := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  let H := J.privatizeEnds (J.boundaryDetachSide lab D)
  let det := J.boundaryBalanceLabels lab D anchor
  let real := univ.filter (fun e => assigned (H.tail e) ≠ assigned (H.head e))
  let A := system (H.boundaryCircuitSystem assigned) pin q
  dsimp only
  intro hubs hfixed
  change ∀ (res : Finset _) (cs : List (Circuit A)),
    bag A cs + res.val = (boundaryAugmentedCopies (T := T) real q).val →
    FiveActual.Exceptional A res → ∃ C ∈ cs, HasDecomposition A (res.val + C.edges)
  apply H.boundaryAuxiliary_zero_donor_from_positive assigned real pin noTypes (fun _ he => (mem_filter.mp he).2)
  intro onto
  let oldAssign : V → Fin 5 := fun v => assigned (.inl (.inl v))
  have seedFixed (v : V) (hv : v ∈ seed) : oldAssign v = merge (Fin.last k) := by
    apply hfixed (.inl (.inl v))
    change lab (.inl v) = some (Fin.last k)
    simp [lab, boundaryFinLabel, boundaryFullLabel, O, hv]
  have blockFixed (i : Fin k) (v : V) (hv : labels v = some i) : oldAssign v = merge i.castSucc := by
    have ho : v ∈ O := by
      by_contra h
      exact Option.some_ne_none i (hv.symm.trans (hOutside v (by simpa [O] using h)))
    apply hfixed (.inl (.inl v))
    change lab (.inl v) = some i.castSucc
    simp [lab, boundaryFinLabel, boundaryFullLabel, ho, hv]
  have allRepresented (ℓ : Fin 5) :
      ℓ = merge (Fin.last k) ∨ ∃ i v, labels v = some i ∧ ℓ = merge i.castSucc := by
    obtain ⟨w, rfl⟩ := onto ℓ
    exact represented w
  obtain ⟨ℓ, hlo, hhi⟩ := F.boundaryAmbient_small_original_shore seed labels merge oldAssign hμ
    ((R.onEdges_maxMultiplicity_le copies).trans hm) hDense hN hS seedFixed blockFixed allRepresented
  refine ⟨ℓ, ?_⟩
  intro Y hcard hY
  have slack := R.boundaryFin_detached_ambient_positive_slack copies O labels
    (fun v hv => hOutside v (by simpa [O] using hv)) hμ hr hm hD D anchor merge assigned ℓ Y hY hcard
    ?_ ?_ hubs hfixed
  · dsimp only
    convert slack using 4
    · ext e
      simp only [mem_inter, mem_cutEdges, mem_filter, mem_univ, true_and, H, J, lab, F, real]
    · apply congrArg Finset.card
      ext e
      simp only [mem_inter, mem_cutEdges, mem_filter, mem_univ, true_and, H, J, lab, F, real]
  · convert hlo using 3
    ext v
    simp [oldAssign]
  · convert hhi using 3
    ext v
    simp [oldAssign]

end AmbientDonor

#audit_mathlib_axioms boundaryCircuit_exceptional_marks
#audit_mathlib_axioms boundaryAmbient_small_original_shore
#audit_mathlib_axioms boundaryAuxiliary_zero_donor_from_positive
#audit_mathlib_axioms boundaryFin_zero_donor

end Stiebitz.Multigraph
