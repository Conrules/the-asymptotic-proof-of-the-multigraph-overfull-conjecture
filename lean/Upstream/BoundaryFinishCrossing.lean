import Upstream.BoundaryReturnEdges
import Upstream.BoundaryFinalStages
import StiebitzOverfull.BoundaryInitialTargets
import StiebitzOverfull.PaletteLayers

/-! Undo the temporary assignments of exceptional vertices after returning
the omitted copies. Full coverage at those vertices accounts for the extra
parity contribution in each merged block. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Multigraph V E) {k q μ : ℕ}

/-- Split the covered vertices of an assigned label into the whole original
labels it contains and the saturated exceptional vertices assigned to it. -/
theorem boundary_assigned_coverage [DecidableEq L]
    (labels : V → Option (Fin k)) (component : Fin k → L) (assigned : V → L)
    (fixed : ∀ v i, labels v = some i → assigned v = component i)
    (C : G.ColouringOn univ q)
    (sat : ∀ v, labels v = none → ∀ x, x ∈ C.coloursAt v) (x : Fin q) (l : L) :
    ((univ.filter fun v => assigned v = l).filter fun v => x ∈ C.coloursAt v).card =
      (univ.filter fun v => labels v = none ∧ assigned v = l).card +
        ∑ i ∈ univ.filter (fun i => component i = l),
          ((labelledBlock labels i).filter fun v => x ∈ C.coloursAt v).card := by
  let U : Finset V := univ.filter fun v => labels v = none ∧ assigned v = l
  let I : Finset (Fin k) := univ.filter fun i => component i = l
  let A (i : Fin k) : Finset V := (labelledBlock labels i).filter fun v => x ∈ C.coloursAt v
  have apart : (I : Set (Fin k)).PairwiseDisjoint A := by
    intro i _ j _ hij
    change Disjoint (A i) (A j)
    rw [Finset.disjoint_left]
    intro v hv hw
    have hvi : labels v = some i := by simpa [A, labelledBlock] using (mem_filter.mp hv).1
    have hvj : labels v = some j := by simpa [A, labelledBlock] using (mem_filter.mp hw).1
    exact hij (Option.some.inj (hvi.symm.trans hvj))
  have apartU : Disjoint U (I.biUnion A) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw
    have hvi : labels v = some i := by simpa [A, labelledBlock] using (mem_filter.mp hi).1
    have hvn : labels v = none := (mem_filter.mp hv).2.1
    simp [hvn] at hvi
  have split : ((univ.filter fun v => assigned v = l).filter fun v => x ∈ C.coloursAt v) =
      U ∪ I.biUnion A := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion, U, I, A, labelledBlock]
    constructor
    · rintro ⟨hv, hc⟩
      cases h : labels v with
      | none => exact Or.inl ⟨rfl, hv⟩
      | some i => exact Or.inr ⟨i, (fixed v i h).symm.trans hv, rfl, hc⟩
    · rintro (⟨h, hv⟩ | ⟨i, hi, h, hc⟩)
      · exact ⟨hv, sat v h x⟩
      · exact ⟨(fixed v i h).trans hi, hc⟩
  rw [split, Finset.card_union_of_disjoint apartU, Finset.card_biUnion apart]

/-- A whole colouring gives a total assignment on the same edge copies. -/
noncomputable def ColouringOn.boundaryTotal (C : G.ColouringOn univ q) (e : E) : Fin q :=
  C.colour ⟨e, mem_univ e⟩

omit [Fintype V] [DecidableEq V] in
theorem ColouringOn.boundaryTotal_proper (C : G.ColouringOn univ q) :
    G.ProperColoring (C.boundaryTotal G) := by
  intro e f hneq hj hcol
  exact C.proper (e := ⟨e, mem_univ e⟩) (f := ⟨f, mem_univ f⟩)
    (fun he => hneq (congrArg Subtype.val he)) hj hcol

theorem ColouringOn.boundaryTotal_cover (C : G.ColouringOn univ q) (labels : V → Option (Fin k))
    (x : Fin q) (i : Fin k) :
    G.boundaryCoverCount labels (C.boundaryTotal G) x i =
      ((labelledBlock labels i).filter fun v => x ∈ C.coloursAt v).card := by
  unfold boundaryCoverCount
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, labelledBlock, C.mem_coloursAt]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e, he, hc⟩
    exact ⟨⟨e, mem_univ e⟩, he, hc⟩
  · rintro ⟨e, he, hc⟩
    exact ⟨e, he, hc⟩



set_option maxHeartbeats 1500000 in
/-- After circuit recolouring has produced the required assigned-label
parities on the crossing copies, return all omitted copies, undo the
exceptional assignments, and restore the original boundary colouring. -/
theorem boundary_finish_from_crossing_colouring [DecidableEq L]
    (labels : V → Option (Fin k)) (anchor : Fin k)
    (hk : k ≤ 5) (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (full : ∀ u, labels u = none → G.degree u = q)
    (low : ∀ v, labels v ≠ none → (G.degree v : ℝ) ≤ (boundaryEdgeFraction : ℝ) * q)
    (mult : G.maxMultiplicity ≤ μ)
    (small : (μ : ℝ) * (univ.filter fun v => labels v = none).card ≤ (boundaryEdgeFraction : ℝ) * q)
    (fewEdges : (μ : ℝ) * Fintype.card E ≤ (boundaryEdgeFraction : ℝ) * (q : ℝ)^2)
    (target : Fin k → ℕ)
    (rows : ∀ i, (∑ v ∈ labelledBlock labels i, G.degree v) % 2 = (q * target i) % 2) :
    let a : ℝ := boundaryEdgeFraction
    let D := G.boundaryLargeCopies labels (a := a) (q := q)
    let J := G.privatizeEnds (G.boundaryDetachSide labels D)
    let lab := G.boundaryBalanceLabels labels D anchor
    let Q := G.boundarySwitchGraph labels a q
    ∀ (component : Fin k → L) (assigned : V ⊕ E → L)
      (_component_fibre : ∀ j i, component i = component j ↔ Q.Reachable j i)
      (_fixed : ∀ v i, lab v = some i → assigned v = component i)
      (X I₁ I₂ I₃ : Finset E) (_disjoint : Disjoint X I₁) (_all : ((X ∪ I₁) ∪ I₂) ∪ I₃ = univ)
      (crossing : J.ColouringOn X q) (Sel : Finset (Fin q)) (d s : ℕ)
      (_selectedDegree : ∀ w, ((X.filter (fun e => ∃ he : e ∈ X, crossing.colour ⟨e, he⟩ ∈ Sel)).filter
        (J.Incides w)).card ≤ d)
      (_internalDegree : ∀ e ∈ I₁, ∀ w, J.Incides w e →
        ((I₁.filter (J.Incides w)).card : ℝ) ≤ 41 * a * q)
      (_enough : s ≤ Sel.card) (_reserve : 2 * (d : ℝ) + 82 * a * q < s)
      (_privateEnds : ∀ e ∈ I₂, ∃ u x, J.HasEndpoints u x e ∧ J.degree u ≤ q ∧ J.degree x ≤ 1)
      (_lowDegree : ∀ e ∈ I₃, ∀ w, J.Incides w e → (J.degree w : ℝ) ≤ a * q)
      (_inner : ∀ e ∈ I₁ ∪ I₂ ∪ I₃, assigned (J.tail e) = assigned (J.head e))
      (_crossingParity : ∀ x l,
        ((univ.filter fun v => assigned v = l).filter fun v => x ∈ crossing.coloursAt v).card % 2 =
        ((univ.filter fun v => lab v = none ∧ assigned v = l).card +
          ∑ i ∈ univ.filter (fun i => component i = l), target i) % 2),
      ∃ g : E → Fin q, G.ProperColoring g ∧
        (∀ u, labels u = none → ∀ x, ∃ e, G.Incides u e ∧ g e = x) ∧
        (∀ i x, G.boundaryCoverCount labels g x i % 2 = target i % 2) ∧
        ∀ x, ((univ.filter fun e => g e = x).card : ℝ) ≤ (Fintype.card E : ℝ) / q + 5 := by
  let a : ℝ := boundaryEdgeFraction
  let D := G.boundaryLargeCopies labels (a := a) (q := q)
  let J := G.privatizeEnds (G.boundaryDetachSide labels D)
  let lab := G.boundaryBalanceLabels labels D anchor
  let Q := G.boundarySwitchGraph labels a q
  dsimp only
  intro component assigned component_fibre fixed X I₁ I₂ I₃ disjoint all crossing Sel d s
    selectedDegree internalDegree enough reserve privateEnds lowDegree inner crossingParity
  have one : 1 ≤ a * q := by
    have h : (1 : ℚ) ≤ boundaryEdgeFraction * (q : ℚ) := one_le_boundaryEdgeFraction_mul_budget hμ hD
    dsimp [a]
    exact_mod_cast h
  have ha : 0 ≤ a := Rat.cast_nonneg.mpr boundaryEdgeFraction_pos.le
  have hhalf : 2 * a < 1 := by
    have h : 2 * boundaryEdgeFraction < (1 : ℚ) := by
      unfold boundaryEdgeFraction boundarySwitchWeight
      linarith [boundaryReserveFraction_le_one]
    dsimp [a]
    exact_mod_cast h
  have qpos : 0 < q := Nat.pos_of_ne_zero (fun h => by
    simp [h] at one
    norm_num at one)
  have greedy : 2 * a * q < q := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hhalf (Nat.cast_pos.mpr qpos : (0 : ℝ) < q)
  obtain ⟨C', _, parity, covered⟩ := J.boundary_return_omitted_copies assigned qpos
    X I₁ I₂ I₃ disjoint crossing Sel d s ha selectedDegree internalDegree enough reserve
    privateEnds lowDegree greedy inner
  let C : J.ColouringOn univ q := all ▸ C'
  have same (v : V ⊕ E) : C.coloursAt v = C'.coloursAt v :=
    ColouringOn.coloursAt_transport all C' v
  have hs : J.BoundarySwitchHypotheses lab a q :=
    G.boundaryDetach_switch_hypotheses labels anchor one hk full low mult small
  have sat : ∀ v, lab v = none → ∀ x, x ∈ C.coloursAt v := by
    intro v hv x
    rw [same]
    apply covered v _ x
    rw [all, J.onEdges_degree, inter_univ]
    exact hs.saturated v hv
  apply G.boundary_finish_from_combined_parity labels anchor hk hμ hD full low mult small fewEdges
    target (C.boundaryTotal J) (C.boundaryTotal_proper J) rows
  intro j x
  change (∑ i ∈ univ.filter (fun i => Q.Reachable j i), J.boundaryCoverCount lab (C.boundaryTotal J) x i) % 2 =
    (∑ i ∈ univ.filter (fun i => Q.Reachable j i), target i) % 2
  have hparts : (univ.filter fun i => Q.Reachable j i) =
      (univ.filter fun i => component i = component j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact (component_fibre j i).symm
  rw [hparts]
  simp_rw [C.boundaryTotal_cover J lab]
  let T : Finset (V ⊕ E) := univ.filter fun v => assigned v = component j
  have hr : (T.filter fun v => x ∈ C'.coloursAt v).card % 2 =
      (T.filter fun v => x ∈ crossing.coloursAt v).card % 2 := by
    convert parity x (component j) using 2 <;>
      apply congrArg Finset.card <;> ext v <;>
      simp only [T, mem_filter, C'.mem_coloursAt, crossing.mem_coloursAt]
  have h : ((univ.filter fun v => assigned v = component j).filter fun v => x ∈ C.coloursAt v).card % 2 =
      ((univ.filter fun v => lab v = none ∧ assigned v = component j).card +
        ∑ i ∈ univ.filter (fun i => component i = component j), target i) % 2 := by
    simp_rw [same]
    exact hr.trans (crossingParity x (component j))
  rw [J.boundary_assigned_coverage lab component assigned fixed C sat x (component j)] at h
  omega

#audit_mathlib_axioms boundary_finish_from_crossing_colouring

/-- The crossing-copy stage, stated on the precise detached graph. This
collects the colouring, its parities, and the inventories to return. -/
structure BoundaryCrossingWitness [DecidableEq L] (labels : V → Option (Fin k))
    (Q : SimpleGraph (Fin k)) (a : ℝ) (q : ℕ) (target : Fin k → ℕ) where
  component : Fin k → L
  assigned : V → L
  fibres : ∀ j i, component i = component j ↔ Q.Reachable j i
  fixed : ∀ v i, labels v = some i → assigned v = component i
  crossingCopies : Finset E
  innerCopies : Finset E
  privateCopies : Finset E
  lowCopies : Finset E
  disjoint : Disjoint crossingCopies innerCopies
  all : ((crossingCopies ∪ innerCopies) ∪ privateCopies) ∪ lowCopies = univ
  crossing : G.ColouringOn crossingCopies q
  selected : Finset (Fin q)
  selectedBound : ℕ
  reserveSize : ℕ
  selectedDegree : ∀ w, ((crossingCopies.filter (fun e => ∃ he : e ∈ crossingCopies,
    crossing.colour ⟨e, he⟩ ∈ selected)).filter (G.Incides w)).card ≤ selectedBound
  innerDegree : ∀ e ∈ innerCopies, ∀ w, G.Incides w e →
    ((innerCopies.filter (G.Incides w)).card : ℝ) ≤ 41 * a * q
  enough : reserveSize ≤ selected.card
  reserve : 2 * (selectedBound : ℝ) + 82 * a * q < reserveSize
  privateEnds : ∀ e ∈ privateCopies, ∃ u x, G.HasEndpoints u x e ∧ G.degree u ≤ q ∧ G.degree x ≤ 1
  lowDegree : ∀ e ∈ lowCopies, ∀ w, G.Incides w e → (G.degree w : ℝ) ≤ a * q
  inner : ∀ e ∈ innerCopies ∪ privateCopies ∪ lowCopies, assigned (G.tail e) = assigned (G.head e)
  parity : ∀ x l,
    ((univ.filter fun v => assigned v = l).filter fun v => x ∈ crossing.coloursAt v).card % 2 =
    ((univ.filter fun v => labels v = none ∧ assigned v = l).card +
      ∑ i ∈ univ.filter (fun i => component i = l), target i) % 2

set_option maxHeartbeats 1200000 in
/-- A checked crossing witness suffices for the final restored colouring. -/
theorem boundary_finish_from_crossing_witness [DecidableEq L]
    (labels : V → Option (Fin k)) (anchor : Fin k)
    (hk : k ≤ 5) (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (full : ∀ u, labels u = none → G.degree u = q)
    (low : ∀ v, labels v ≠ none → (G.degree v : ℝ) ≤ (boundaryEdgeFraction : ℝ) * q)
    (mult : G.maxMultiplicity ≤ μ)
    (small : (μ : ℝ) * (univ.filter fun v => labels v = none).card ≤ (boundaryEdgeFraction : ℝ) * q)
    (fewEdges : (μ : ℝ) * Fintype.card E ≤ (boundaryEdgeFraction : ℝ) * (q : ℝ)^2)
    (target : Fin k → ℕ)
    (rows : ∀ i, (∑ v ∈ labelledBlock labels i, G.degree v) % 2 = (q * target i) % 2) :
    let a : ℝ := boundaryEdgeFraction
    let D := G.boundaryLargeCopies labels (a := a) (q := q)
    let J := G.privatizeEnds (G.boundaryDetachSide labels D)
    let lab := G.boundaryBalanceLabels labels D anchor
    J.BoundaryCrossingWitness (L := L) lab (G.boundarySwitchGraph labels a q) a q target →
    ∃ g : E → Fin q, G.ProperColoring g ∧
      (∀ u, labels u = none → ∀ x, ∃ e, G.Incides u e ∧ g e = x) ∧
      (∀ i x, G.boundaryCoverCount labels g x i % 2 = target i % 2) ∧
      ∀ x, ((univ.filter fun e => g e = x).card : ℝ) ≤ (Fintype.card E : ℝ) / q + 5 := by
  dsimp only
  intro W
  exact G.boundary_finish_from_crossing_colouring labels anchor hk hμ hD full low mult small fewEdges
    target rows W.component W.assigned W.fibres W.fixed W.crossingCopies W.innerCopies W.privateCopies
    W.lowCopies W.disjoint W.all W.crossing W.selected W.selectedBound W.reserveSize W.selectedDegree
    W.innerDegree W.enough W.reserve W.privateEnds W.lowDegree W.inner W.parity

#audit_mathlib_axioms boundary_finish_from_crossing_witness

end Stiebitz.Multigraph
