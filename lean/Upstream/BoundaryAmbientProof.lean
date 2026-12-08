import Upstream.BoundaryAmbientAssembly
import Upstream.BoundaryAmbientDonorData
import Upstream.BoundaryRepresentedLabels

/-! The ambient appendix lemma, including the five-label exception with
zero auxiliary types. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz

open Multigraph Overfull ContractCircuit ColorCircuits BoundaryAugment FiveInventory

set_option maxHeartbeats 2500000 in
/-- The selected records and strongest-link assignment make every moved
label an occupied original shore or the seed shore. The smallest one gives
the donor circuit required by the zero-auxiliary absorption step. -/
theorem boundaryAmbient_zero_circuit_cases (k : ℕ) : BoundaryAmbientZeroCircuitCases k := by
  intro V E _ _ _ _ R q μ seed copies labels
  dsimp only
  intro hμ hD _ hreg hcap hN hS _ _ _ hlow _ _ hdense
  let F := R.onEdges copies
  let O := seedᶜ
  let J := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
  let H := J.privatizeEnds (J.boundaryDetachSide lab D)
  let det := J.boundaryBalanceLabels lab D (Fin.last k)
  let merge := H.boundaryComponent det boundaryEdgeFraction q
  let target := boundaryFinTarget O labels
  unfold Multigraph.BoundaryAmbientZeroCircuitStep
  dsimp only
  intro colour marked main _ mainLower P noTypes res cs hbag obstruction
  let initial := H.boundaryAssignment det boundaryEdgeFraction q main
  let moved := boundaryReassign initial P.requirements
  let encoded := P.encoding ∘ moved
  let encodedMerge := P.encoding ∘ merge
  let real := H.boundaryAssignedCopies moved
  let pin (t : BoundaryPairKind P.kind) (b : Bool) := (P.pair (t, b)).val
  let A := system (H.boundaryCircuitSystem encoded) pin q
  have hq : 0 < q := by
    have one : (1 : ℚ) ≤ boundaryEdgeFraction * q := one_le_boundaryEdgeFraction_mul_budget hμ hD
    by_contra! hn
    have hz : q = 0 := Nat.eq_zero_of_le_zero hn
    have hbad : (1 : ℚ) ≤ 0 := by simpa [hz] using one
    exact (not_le_of_gt zero_lt_one) hbad
  have occupied := H.boundary_selected_labels_represented (by omega : 1 ≤ k + 1) hq
    det main mainLower colour marked ∅ target P
  have represented := F.boundaryFin_detached_labels_represented (q := q) O labels D encodedMerge encoded
    (fun w => by
      obtain ⟨i, v, hv, he⟩ := occupied w
      exact ⟨i, v, hv, congrArg P.encoding he⟩)
  have hubs : ∀ e ∈ D, ∃ u i, lab u = none ∧ J.BoundaryLink lab u i e := J.boundaryLargeCopies_hubs lab
  have fixed (w i) (hw : det w = some i) : encoded w = encodedMerge i :=
    congrArg P.encoding (P.fixed_labels w i hw)
  have real_eq : real = univ.filter (fun e => encoded (H.tail e) ≠ encoded (H.head e)) := by
    ext e
    rw [H.mem_boundaryAssignedCopies moved]
    simp [BoundaryCrosses, encoded, P.encoding.injective.eq_iff]
  have hbag' : bag A cs + res.val = (boundaryAugmentedCopies (T := BoundaryPairKind P.kind) real q).val := hbag
  rw [real_eq] at hbag'
  exact R.boundaryFin_zero_donor copies seed labels (fun v hv => (hlow v hv).2) hμ hreg hcap hD hN hS hdense
    D (Fin.last k) encodedMerge encoded represented pin noTypes hubs fixed res cs hbag' obstruction

#audit_mathlib_axioms boundaryAmbient_zero_circuit_cases

/-- The exact ambient statement at each positive count of active labels. -/
theorem boundaryAmbientCase_theorem (k : ℕ) (_kpos : 0 < k) : BoundaryAmbientCase k := by
  exact boundaryAmbientCase_of_zero_circuit_step (boundaryAmbient_zero_circuit_cases k)

/-- The ambient boundary-colouring assertion of Appendix B. -/
theorem boundaryAmbient_theorem : BoundaryAmbientTheorem :=
  boundaryAmbient_of_positive_cases boundaryAmbientCase_theorem

#audit_mathlib_axioms boundaryAmbientCase_theorem
#audit_mathlib_axioms boundaryAmbient_theorem

end Stiebitz
