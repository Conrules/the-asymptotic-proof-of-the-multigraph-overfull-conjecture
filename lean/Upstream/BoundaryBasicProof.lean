import Upstream.BoundaryBasicLeaf
import Upstream.BoundaryAssignedCutTransfer
import Upstream.BoundaryReturnInventory
import Upstream.BoundaryCoreCrossing

/-! The nonambient boundary lemma, from the initially erased edge through the
crossing circuits and the restoration of all edge copies. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

open Overfull ContractCircuit BoundaryAugment FiveInventory

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (F : Multigraph V E) {k q μ : ℕ} (labels : V → Option (Fin k))

set_option maxHeartbeats 2400000 in
/-- Complete the crossing colouring on the nonambient boundary's actual
graph, then return the internal copies and restore the original labels. -/
theorem boundaryBasic_construct
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hN : (F.order : ℚ) ≤ 5 * ((q : ℚ) / μ)) (hdeg : F.maxDegree ≤ q)
    (hcap : F.maxMultiplicity ≤ μ) (hoc : F.OddCapacity q) (hk : k ≤ 4)
    (small : ((exceptionalVertices univ labels).card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ))
    (dense : F.BoundaryBlocksDense q labels)
    (missing : k = 4 → ∀ u ∈ exceptionalVertices univ labels, q - F.degree u ≤ 1)
    (herase : ∃ e : E, (F.onEdges (univ.erase e)).EdgeColorable q) :
    F.BoundaryColourable q univ labels (exceptionalVertices univ labels) := by
  classical
  let a : ℚ := boundaryEdgeFraction
  let J := F.privateLeafBoundary q univ labels
  let lab := F.boundaryFinLabel (q := q) univ labels
  let D := J.boundaryLargeCopies lab (a := (a : ℝ)) (q := q)
  let side := J.boundaryDetachSide lab D
  let H := J.privatizeEnds side
  let anchor := Fin.last k
  let det := J.boundaryBalanceLabels lab D anchor
  let target := boundaryFinTarget univ labels
  let K := H.BoundaryComponents det a q
  let merge : Fin (k + 1) → K := H.boundaryComponent det a q
  have hOutside : ∀ v ∉ (univ : Finset V), labels v = none := fun _ hv => (hv (mem_univ _)).elim
  have hubs := J.boundaryLargeCopies_hubs lab (a := (a : ℝ)) (q := q)
  have one : 1 ≤ (a : ℝ) * q := by exact_mod_cast one_le_boundaryEdgeFraction_mul_budget hμ hD
  have hμ' : (1 : ℚ) ≤ μ := by exact_mod_cast hμ
  have qbig : (720 : ℚ) < q := (boundaryDegreeRatio_gt_720.trans_le hD).trans_le
    (div_le_self (Nat.cast_nonneg q) hμ')
  have qbigN : 720 < q := by exact_mod_cast qbig
  have qpos : 0 < q := by omega
  obtain ⟨est, hs, _, initial⟩ := F.boundaryBasic_initial_ready labels hk hμ hD hdeg hcap hN small dense herase
  obtain ⟨colour, proper, marked, hmark, _, prior⟩ := initial
  have hsmallH : (μ : ℚ) * (univ.filter (fun w => det w = none)).card ≤ a * q := by
    have heq : (univ.filter (fun w => det w = none)) =
        (univ.filter (fun v => lab v = none)).map Function.Embedding.inl := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_map]
      change J.boundaryBalanceLabels lab D anchor w = none ↔ _
      rw [J.boundaryBalanceLabels_none_iff lab D anchor hubs]
      constructor
      · rintro ⟨v, rfl, hv⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, rfl, hv⟩
    rw [heq, card_map]
    exact_mod_cast est.small
  have hcapH : H.maxMultiplicity ≤ μ := J.privatized_maxMultiplicity_le side hμ est.mult
  have lowH : ∀ w, det w ≠ none → (H.degree w : ℚ) ≤ a * q := fun w hw => by exact_mod_cast hs.labelledDegree w hw
  have hgeometry (h4 : k = 4) := F.boundaryBasic_detached_last_geometry labels (missing h4)
  let leaf := if k = 4 then H.boundaryLeafColours det anchor colour else ∅
  have hleaf : (leaf.card : ℚ) ≤ a * q := by
    by_cases h4 : k = 4
    · rw [show leaf = H.boundaryLeafColours det anchor colour from if_pos h4]
      have card := H.boundaryLeafColours_card_le det anchor colour (hgeometry h4).2
      calc
        _ ≤ ((univ.filter (fun w => det w = none)).card : ℚ) := by exact_mod_cast card
        _ ≤ (μ : ℚ) * (univ.filter (fun w => det w = none)).card :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) hμ'
        _ ≤ _ := hsmallH
    · rw [show leaf = ∅ from if_neg h4, card_empty, Nat.cast_zero]
      exact mul_nonneg boundaryEdgeFraction_pos.le (Nat.cast_nonneg q)
  obtain ⟨main, _, mainLower, ⟨P⟩⟩ := H.boundary_selected_pairs hμ hD qpos (by omega) (by omega)
    det hs.saturated lowH hcapH hsmallH colour proper marked leaf hmark hleaf target
    (fun c hc i => prior i c hc)
  let moved : _ → K := boundaryReassign (H.boundaryAssignment det a q main) P.requirements
  let weight := boundaryAssignedTarget det merge moved target
  let label : _ → Fin 5 := P.encoding ∘ moved
  let real := H.boundaryAssignedCopies moved
  let pin (t : BoundaryPairKind P.kind) (b : Bool) : Fin 5 := (P.pair (t, b)).val
  let tgt (s : Fin 5 → Bool) : ℕ := ∑ l ∈ univ.filter (fun l => s (P.encoding l) = true), weight l
  have hcross (e) (he : e ∈ real) : label (H.tail e) ≠ label (H.head e) :=
    P.encoding.injective.ne ((H.mem_boundaryAssignedCopies moved).mp he)
  have hpin (t : BoundaryPairKind P.kind) : pin t false ≠ pin t true := by
    intro h
    have h' := P.pair.injective (Subtype.ext h)
    exact Bool.false_ne_true (congrArg Prod.snd h')
  have htypes (s : Fin 5 → Bool) : (splitTypes pin s).card % 2 = tgt s % 2 :=
    boundary_encoded_splitTypes_card_mod P.encoding weight P.pair s
  have pinRange (t : BoundaryPairKind P.kind) (b : Bool) : pin t b ∈ Set.range P.encoding := by
    obtain ⟨l, _, hl⟩ := mem_map.mp (P.pair (t, b)).property
    exact ⟨l, hl⟩
  have hreal : real = univ.filter (fun e => moved (H.tail e) ≠ moved (H.head e)) := by
    ext e
    simp [real, H.mem_boundaryAssignedCopies, BoundaryCrosses]
  obtain ⟨rows, odd, even⟩ := F.boundaryFin_detached_crossing_cut_data univ labels hOutside hdeg hoc D anchor
    merge moved hubs P.fixed_labels hs.saturated est.rows
  have hdegH (v) : H.degree v ≤ q := by
    by_cases hv : det v = none
    · exact (hs.saturated v hv).le
    · have hl := lowH v hv
      have ha : a ≤ 1 := boundaryEdgeFraction_le_one
      exact_mod_cast hl.trans ((mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg q)).trans_eq (one_mul _))
  have hdegree (v) : (((real.filter (fun e => colour e ∈ P.selected)).filter (H.Incides v)).card : ℚ) ≤
      3 * boundarySwitchWeight * P.selected.card + (μ : ℚ) * boundaryRecordLimit := by
    have hr : (real.filter (fun e => colour e ∈ P.selected)).filter (H.Incides v) =
        H.boundaryCrossingAt moved (univ.filter (fun e => colour e ∈ P.selected)) v := by
      ext e
      simp only [boundaryCrossingAt, mem_filter, mem_univ, true_and, real, H.mem_boundaryAssignedCopies]
      tauto
    rw [hr]
    exact P.selected_degree v
  have noex (res : Finset (AuxEdge _ (BoundaryPairKind P.kind) q)) :
      ¬Nonempty (FiveActual.Exceptional (system (H.boundaryCircuitSystem label) pin q) res) := by
    by_cases h4 : k = 4
    · have excluded : H.boundaryLeafColours det anchor colour ⊆ leaf := by simp [leaf, h4]
      have avoid (u) (hu : det u = none) := P.reassigned_ne_leaf H det anchor a qpos (by omega) one
        hs.saturated (hgeometry h4).2 main mainLower colour marked leaf target μ excluded hu
      have disjointLabel (i : Fin (k + 1)) :=
        (H.boundary_leaf_component_eq_iff det anchor a qpos one hs.saturated (hgeometry h4).2 i).mp
      apply H.boundary_no_exception_at_leaf label pin (P.encoding (merge anchor)) res _ hpin
      intro v hv
      exact P.encoded_leaf_degree H det anchor a main colour marked leaf target μ disjointLabel avoid (hgeometry h4).1 v hv
    · have few : Fintype.card K < 5 := (H.card_boundaryComponents_le det a q).trans_lt (by omega)
      exact H.boundary_no_exception_of_fewer_labels P.encoding few moved pin pinRange res
  obtain ⟨C, selected, d, enough, selectedDegree, reserve, parity⟩ :=
    H.boundary_core_crossing hμ hD label P.kind pin real colour proper marked P.selected hmark hcross hpin
      (fun c hc => P.circuits c hc) tgt htypes
      (fun s => by rw [hreal]; exact rows (s ∘ P.encoding))
      (fun v => (H.onEdges_degree_le real v).trans (hdegH v))
      (fun s => by rw [hreal]; exact odd (s ∘ P.encoding))
      (fun s => by rw [hreal]; exact even (s ∘ P.encoding))
      P.row_parity P.selected_large hdegree
      (fun _ res _ _ ex => (noex res ⟨ex⟩).elim)
  obtain ⟨I₁, I₂, I₃, disjoint, all, innerDegree, privateEnds, lowDegree, inner⟩ :=
    H.boundary_return_inventories det hs moved real (fun _ => H.mem_boundaryAssignedCopies moved)
  apply F.boundaryColourable_of_crossing_witness (L := K) univ labels hk hμ hD hOutside est
  refine ⟨merge, moved, ?_, P.fixed_labels, real, I₁, I₂, I₃, disjoint, all, C, selected, d,
    P.selected.card, selectedDegree, innerDegree, enough, ?_, privateEnds, lowDegree, inner, ?_⟩
  · intro j i
    rw [eq_comm, H.boundaryComponent_eq_iff det a q, J.boundaryDetach_switchGraph lab D anchor hubs]
  · exact_mod_cast reserve
  · intro x l
    let s (n : Fin 5) : Bool := decide (n = P.encoding l)
    have hs₁ : (univ.filter (fun v => s (label v) = true)) = univ.filter (fun v => moved v = l) := by
      ext v
      simp [s, label, P.encoding.injective.eq_iff]
    have hs₂ : (univ.filter (fun j => s (P.encoding j) = true)) = {l} := by
      ext j
      simp [s, P.encoding.injective.eq_iff]
    have hp := parity x s
    rw [hs₁] at hp
    unfold tgt at hp
    rw [hs₂, sum_singleton] at hp
    convert hp using 2 <;> simp [ColouringOn.coveredCount, weight, boundaryAssignedTarget,
      boundaryAssignedExceptional, boundaryAssignedOriginalLabels, det, target, J, lab, D, a, anchor]

#audit_mathlib_axioms boundaryBasic_construct

end Stiebitz.Multigraph

namespace Stiebitz

/-- Appendix B's nonambient boundary-colouring theorem. -/
theorem boundaryBasic_proof : BoundaryBasicTheorem := by
  intro V E _ _ _ _ F q μ k labels
  dsimp only
  intro hμ hD hN hdeg hcap hoc _ hk small dense missing herase
  exact F.boundaryBasic_construct labels hμ hD hN hdeg hcap hoc hk small dense missing herase

#audit_mathlib_axioms boundaryBasic_proof

end Stiebitz
