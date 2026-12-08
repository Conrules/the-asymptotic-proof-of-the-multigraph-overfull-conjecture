import Upstream.BoundaryInitialPhysical
import Upstream.BoundaryReturnInventory
import Upstream.BoundarySelectedPairs
import Upstream.BoundaryAssignedCutTransfer
import Upstream.BoundaryCoreCrossing

/-! Assemble the ambient boundary proof around the exceptional zero-auxiliary
circuit absorption step. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

open Overfull ContractCircuit ColorCircuits BoundaryAugment FiveInventory

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (F : Multigraph V E)

/-- The local absorption obligation for a remaining five-label exception
with no auxiliary edge. All inputs refer to the actual selected circuits
and copies of the stipulated private-leaf graph. -/
def BoundaryAmbientZeroCircuitStep (q μ : ℕ) (O : Finset V) {k : ℕ} (labels : V → Option (Fin k)) : Prop :=
  let J := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
  let H := J.privatizeEnds (J.boundaryDetachSide lab D)
  let det := J.boundaryBalanceLabels lab D (Fin.last k)
  let merge := H.boundaryComponent det boundaryEdgeFraction q
  let target := boundaryFinTarget O labels
  ∀ (colour : _ → Fin q) (marked : Finset (Fin q)) (main : _ → Fin (k + 1)),
    (∀ u j, H.boundaryLinkWeight det q u j ≤ H.boundaryLinkWeight det q u (main u)) →
    (∀ u, det u = none → 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ H.boundaryLinkWeight det q u (main u)) →
    let initial := H.boundaryAssignment det boundaryEdgeFraction q main
    let heavy := H.boundaryHeavyVertices det boundaryEdgeFraction q main
    ∀ P : H.BoundarySelectedPairs det merge initial heavy colour marked ∅ target μ,
      IsEmpty (BoundaryPairKind P.kind) →
      let moved := boundaryReassign initial P.requirements
      let real := H.boundaryAssignedCopies moved
      let pin (t : BoundaryPairKind P.kind) (b : Bool) := (P.pair (t, b)).val
      let A := system (H.boundaryCircuitSystem (P.encoding ∘ moved)) pin q
      ∀ (res : Finset (AuxEdge _ (BoundaryPairKind P.kind) q)) (cs : List (Circuit A)),
        bag A cs + res.val = (boundaryAugmentedCopies (T := BoundaryPairKind P.kind) real q).val →
        FiveActual.Exceptional A res → ∃ C ∈ cs, HasDecomposition A (res.val + C.edges)

set_option maxHeartbeats 3000000 in
/-- The initial proper colouring, the moved-label cut inequalities and the
circuit recolouring give the actual crossing witness and restore all copies. -/
theorem privateLeafBoundary_ambient_of_zero_circuit_step {q μ k : ℕ} (O : Finset V)
    (labels : V → Option (Fin k)) (hk : k ≤ 4) (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hOutside : ∀ v ∉ O, labels v = none) (hdeg : F.maxDegree ≤ q) (hodd : F.OddCapacity q)
    (hest : F.BoundaryFinEstimates O labels q μ)
    (zero : F.BoundaryAmbientZeroCircuitStep q μ O labels) :
    let J := F.privateLeafBoundary q O labels
    let lab := F.boundaryFinLabel (q := q) O labels
    let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
    let H := J.privatizeEnds (J.boundaryDetachSide lab D)
    let det := J.boundaryBalanceLabels lab D (Fin.last k)
    H.BoundaryInitialReady det q (boundaryFinTarget O labels) →
    F.BoundaryColourable q O labels (exceptionalVertices O labels) := by
  let J := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
  let side := J.boundaryDetachSide lab D
  let H := J.privatizeEnds side
  let det := J.boundaryBalanceLabels lab D (Fin.last k)
  let target := boundaryFinTarget O labels
  let merge := H.boundaryComponent det boundaryEdgeFraction q
  dsimp only
  intro hready
  obtain ⟨colour, hp, marked, hmark, _, prior⟩ := hready
  have one : 1 ≤ (boundaryEdgeFraction : ℝ) * q := by
    exact_mod_cast one_le_boundaryEdgeFraction_mul_budget hμ hD
  have hq : 0 < q := by
    by_contra! hn
    have hz : q = 0 := Nat.eq_zero_of_le_zero hn
    simp [hz] at one
    exact (not_le_of_gt zero_lt_one) one
  have hs : H.BoundarySwitchHypotheses det (boundaryEdgeFraction : ℝ) q :=
    J.boundaryDetach_switch_hypotheses lab (Fin.last k) one (by omega) hest.full hest.low hest.mult hest.small
  have hubs : ∀ e ∈ D, ∃ u i, lab u = none ∧ J.BoundaryLink lab u i e := J.boundaryLargeCopies_hubs lab
  have hsmall : (μ : ℚ) * (univ.filter fun w => det w = none).card ≤ boundaryEdgeFraction * q := by
    have same : (univ.filter fun w => det w = none) =
        (univ.filter fun v => lab v = none).map Function.Embedding.inl := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_map]
      change J.boundaryBalanceLabels lab D (Fin.last k) w = none ↔ _
      rw [J.boundaryBalanceLabels_none_iff lab D (Fin.last k) hubs]
      constructor
      · rintro ⟨v, rfl, hv⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, rfl, hv⟩
    rw [same, card_map]
    exact_mod_cast hest.small
  obtain ⟨main, best, mainLower, ⟨P⟩⟩ := H.boundary_selected_pairs hμ hD hq (by omega) (by omega)
    det hs.saturated (fun v hv => by exact_mod_cast hs.labelledDegree v hv)
    (J.privatized_maxMultiplicity_le side hμ hest.mult) hsmall colour hp marked ∅ hmark
    (by positivity [boundaryEdgeFraction_pos]) target (fun x hx i => prior i x hx)
  let initial := H.boundaryAssignment det boundaryEdgeFraction q main
  let moved := boundaryReassign initial P.requirements
  let real := H.boundaryAssignedCopies moved
  let encoded := P.encoding ∘ moved
  let pin (t : BoundaryPairKind P.kind) (b : Bool) := (P.pair (t, b)).val
  let weight := boundaryAssignedTarget det merge moved target
  let tgt (s : Fin 5 → Bool) := ∑ i ∈ univ.filter (fun i => s (P.encoding i) = true), weight i
  have hCross (e) : e ∈ real ↔ moved (H.tail e) ≠ moved (H.head e) :=
    H.mem_boundaryAssignedCopies moved
  have hc (e) (he : e ∈ real) : encoded (H.tail e) ≠ encoded (H.head e) :=
    fun heq => (hCross e).mp he (P.encoding.injective heq)
  have hsplit (t : BoundaryPairKind P.kind) : pin t false ≠ pin t true := by
    intro he
    have hp' := P.pair.injective (Subtype.ext he)
    cases congrArg Prod.snd hp'
  have htypes (s) : (splitTypes pin s).card % 2 = tgt s % 2 :=
    boundary_encoded_splitTypes_card_mod P.encoding weight P.pair s
  have hreal : real = univ.filter (fun e => moved (H.tail e) ≠ moved (H.head e)) := by
    ext e
    simp only [mem_filter, hCross, mem_univ, true_and]
  obtain ⟨rows, odd, even⟩ := F.boundaryFin_detached_crossing_cut_data O labels hOutside hdeg hodd
    D (Fin.last k) merge moved hubs P.fixed_labels hs.saturated hest.rows
  have deg (v) : (H.onEdges real).degree v ≤ q := by
    apply (H.onEdges_degree_le real v).trans
    by_cases hv : det v = none
    · exact (hs.saturated v hv).le
    · have ha : (boundaryEdgeFraction : ℝ) ≤ 1 := by exact_mod_cast boundaryEdgeFraction_le_one
      have h : (boundaryEdgeFraction : ℝ) * q ≤ (q : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
      exact_mod_cast (hs.labelledDegree v hv).trans h
  have hdegree (v) : (((real.filter (fun e => colour e ∈ P.selected)).filter (H.Incides v)).card : ℚ) ≤
      3 * boundarySwitchWeight * P.selected.card + (μ : ℚ) * boundaryRecordLimit := by
    have same : (real.filter (fun e => colour e ∈ P.selected)).filter (H.Incides v) =
        H.boundaryCrossingAt moved (univ.filter fun e => colour e ∈ P.selected) v := by
      ext e
      unfold boundaryCrossingAt
      constructor
      · intro he
        obtain ⟨hf, hv⟩ := mem_filter.mp he
        obtain ⟨hx, hm⟩ := mem_filter.mp hf
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm⟩, hv, (hCross e).mp hx⟩
      · intro he
        obtain ⟨hf, hv, hc⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hCross e).mpr hc, (mem_filter.mp hf).2⟩, hv⟩
    rw [same]
    exact P.selected_degree v
  unfold BoundaryAmbientZeroCircuitStep at zero
  have hzero := zero colour marked main best mainLower P
  obtain ⟨C, selected, d, enough, hCdegree, margin, parity⟩ := H.boundary_core_crossing hμ hD
    encoded P.kind pin real colour hp marked P.selected hmark hc hsplit
    (fun c hc => by simpa [real, encoded, pin, boundaryColourRow, bag] using P.circuits c hc)
    tgt htypes
    (fun s => by
      rw [hreal]
      exact rows (s ∘ P.encoding))
    deg
    (fun s h => by
      rw [hreal]
      exact odd (s ∘ P.encoding) h)
    (fun s h v => by
      rw [hreal]
      exact even (s ∘ P.encoding) h v)
    P.row_parity P.selected_large hdegree hzero
  obtain ⟨I₁, I₂, I₃, hdis, hall, hi₁, hi₂, hi₃, hi⟩ := H.boundary_return_inventories det hs moved real hCross
  have fibres (j i) : merge i = merge j ↔ (J.boundarySwitchGraph lab (boundaryEdgeFraction : ℝ) q).Reachable j i := by
    rw [eq_comm, H.boundaryComponent_eq_iff det boundaryEdgeFraction q,
      J.boundaryDetach_switchGraph lab D (Fin.last k) (a := (boundaryEdgeFraction : ℝ)) (q := q) hubs]
  have singleton (x l) :
      ((univ.filter fun v => moved v = l).filter fun v => x ∈ C.coloursAt v).card % 2 =
        ((univ.filter fun v => det v = none ∧ moved v = l).card +
          ∑ i ∈ univ.filter (fun i => merge i = l), target i) % 2 := by
    let s (i : Fin 5) := decide (i = P.encoding l)
    have hshore : (univ.filter fun v => s (encoded v) = true) = univ.filter (fun v => moved v = l) := by
      ext v
      simp [s, encoded, P.encoding.injective.eq_iff]
    have htarget : tgt s = weight l := by
      have hin : (univ.filter fun i => s (P.encoding i) = true) = {l} := by
        ext i
        simp [s, P.encoding.injective.eq_iff]
      simp [tgt, hin]
    have hx := parity x s
    rw [hshore, htarget] at hx
    simpa only [ColouringOn.coveredCount, weight, boundaryAssignedTarget, boundaryAssignedExceptional,
      boundaryAssignedOriginalLabels, mem_singleton] using hx
  exact F.boundaryColourable_of_crossing_witness O labels hk hμ hD hOutside hest
    ⟨merge, moved, fibres, P.fixed_labels, real, I₁, I₂, I₃, hdis, hall, C, selected, d,
      P.selected.card, hCdegree, hi₁, enough, by exact_mod_cast margin, hi₂, hi₃, hi, singleton⟩

#audit_mathlib_axioms privateLeafBoundary_ambient_of_zero_circuit_step

end Stiebitz.Multigraph

namespace Stiebitz

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

set_option maxHeartbeats 2000000 in
/-- The exact ambient conclusion, conditional on local zero-auxiliary
absorption in the prepared crossing inventory. -/
theorem boundaryAmbient_of_zero_circuit_step (R : Multigraph V E) (q μ : ℕ)
    (seed : Finset V) (copies : Finset E) {k : ℕ} (labels : V → Option (Fin k))
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hreg : R.Regular q) (hcap : R.maxMultiplicity ≤ μ)
    (hN : (R.order : ℚ) ≤ 5 * ((q : ℚ) / μ) + 19 / 4)
    (hS : ((q : ℚ) / μ) / 2 ≤ (seed.card : ℚ))
    (hdis : Disjoint copies (R.insideEdges seed))
    (hodd : (R.onEdges copies).OddCapacity q)
    (herase : ∃ e : ↥copies, ((R.onEdges copies).onEdges (univ.erase e)).EdgeColorable q)
    (hlow : ∀ v ∈ seed, ((R.onEdges copies).degree v : ℚ) ≤ boundaryTolerance * q ∧ labels v = none)
    (hk : k ≤ 4)
    (hsmall : ((exceptionalVertices seedᶜ labels).card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ))
    (hdense : (R.onEdges copies).BoundaryBlocksDense q labels)
    (zero : (R.onEdges copies).BoundaryAmbientZeroCircuitStep q μ seedᶜ labels) :
    (R.onEdges copies).BoundaryColourable q seedᶜ labels ∅ := by
  let F := R.onEdges copies
  have hdeg : F.maxDegree ≤ q :=
    (R.onEdges_maxDegree_le copies).trans ((R.maxDegree_le_iff q).mpr fun v => (hreg v).le)
  have hOutside : ∀ v ∉ seedᶜ, labels v = none := fun v hv => (hlow v (by simpa using hv)).2
  obtain ⟨hest, _, _, ready⟩ := boundaryAmbient_initial_ready R q μ seed copies labels hμ hD hreg hcap
    hN hS hdis herase hlow hk hsmall hdense
  obtain ⟨C, hp, _⟩ := F.privateLeafBoundary_ambient_of_zero_circuit_step seedᶜ labels hk hμ hD hOutside
    hdeg hodd hest zero ready
  exact ⟨C, hp, by simp⟩

#audit_mathlib_axioms boundaryAmbient_of_zero_circuit_step

/-- The five-label absorption obligation on ambient inputs. -/
def BoundaryAmbientZeroCircuitCases (k : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : Multigraph V E) (q μ : ℕ) (seed : Finset V) (copies : Finset E)
    (labels : V → Option (Fin k)),
    let D : ℚ := (q : ℚ) / μ
    let F := R.onEdges copies
    let O := seedᶜ
    let U := exceptionalVertices O labels
    1 ≤ μ → boundaryDegreeRatio ≤ D → Even R.order → R.Regular q → R.maxMultiplicity ≤ μ →
    (R.order : ℚ) ≤ 5 * D + 19 / 4 → D / 2 ≤ (seed.card : ℚ) →
    Disjoint copies (R.insideEdges seed) → F.OddCapacity q →
    (∃ e : ↥copies, (F.onEdges (univ.erase e)).EdgeColorable q) →
    (∀ v ∈ seed, (F.degree v : ℚ) ≤ boundaryTolerance * q ∧ labels v = none) →
    k ≤ 4 → (U.card : ℚ) ≤ boundaryTolerance * D → F.BoundaryBlocksDense q labels →
    F.BoundaryAmbientZeroCircuitStep q μ O labels

/-- The conditional proof at a fixed number of ambient block labels. -/
theorem boundaryAmbientCase_of_zero_circuit_step {k : ℕ}
    (zero : BoundaryAmbientZeroCircuitCases k) : BoundaryAmbientCase k := by
  intro V E _ _ _ _ R q μ seed copies labels
  dsimp only
  intro hμ hD heven hreg hcap hN hS hdis hodd herase hlow hk hsmall hdense
  apply boundaryAmbient_of_zero_circuit_step R q μ seed copies labels hμ hD hreg hcap hN hS
    hdis hodd herase hlow hk hsmall hdense
  exact zero V E R q μ seed copies labels hμ hD heven hreg hcap hN hS hdis hodd herase hlow hk hsmall hdense

#audit_mathlib_axioms boundaryAmbientCase_of_zero_circuit_step

/-- With the local zero-auxiliary clause for positive block counts, the
previously proved zero-block case completes Appendix B's ambient lemma. -/
theorem boundaryAmbient_of_positive_zero_circuit_steps
    (zero : ∀ k : ℕ, 0 < k → BoundaryAmbientZeroCircuitCases k) : BoundaryAmbientTheorem :=
  boundaryAmbient_of_positive_cases (fun k hk => boundaryAmbientCase_of_zero_circuit_step (zero k hk))

#audit_mathlib_axioms boundaryAmbient_of_positive_zero_circuit_steps

end Stiebitz
