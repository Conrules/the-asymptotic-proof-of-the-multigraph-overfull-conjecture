import Upstream.BoundaryCombinedLabels
import Upstream.BoundaryOddPairPaths
import StiebitzOverfull.BoundaryAssignedCuts
import StiebitzOverfull.BoundaryRepairInventory
import StiebitzOverfull.RegularBalancing

/-! Prepare the reserve of crossing circuits after the recorded assignments
have been made on the actual detached graph. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

open Overfull ContractCircuit BoundaryAugment

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype L] [DecidableEq L] (G : Multigraph V E)

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype L] in
/-- The real copies crossing two different assigned labels. -/
noncomputable def boundaryAssignedCopies (assigned : V → L) : Finset E :=
  univ.filter (G.BoundaryCrosses assigned)

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype L] [DecidableEq L] in
theorem mem_boundaryAssignedCopies (assigned : V → L) {e : E} :
    e ∈ G.boundaryAssignedCopies assigned ↔ G.BoundaryCrosses assigned e := by
  simp [boundaryAssignedCopies]

omit [Fintype L] [DecidableEq L] in
private theorem boundary_onEdges_cut_card (copies : Finset E) (S : Finset V) :
    ((G.onEdges copies).cutEdges S).card = (G.cutEdges S ∩ copies).card := by
  rw [G.inventoryCut_card, ← Finset.filter_val, ← Finset.card_def]
  congr 1
  ext e
  exact ⟨fun h => mem_inter.mpr ((mem_filter.mp h).symm),
    fun h => mem_filter.mpr ((mem_inter.mp h).symm)⟩

omit [Fintype L] [DecidableEq L] in
/-- The proper colouring on the actual crossing copies of an assigned cut
has the target parity transferred from its original blocks. -/
theorem boundary_assigned_colour_cut_parity {k q : ℕ} (labels : V → Option (Fin k))
    (merge : Fin k → L) (assigned : V → L) (target : Fin k → ℕ)
    (colour : E → Fin q) (proper : G.ProperColoring colour)
    (fixed : ∀ v i, labels v = some i → assigned v = merge i)
    (full : ∀ u, labels u = none → G.degree u = q)
    (c : Fin q) (prior : ∀ i, G.boundaryCoverCount labels colour c i % 2 = target i % 2)
    (S : Finset L) :
    (G.cutEdges (boundaryAssignedShore assigned S) ∩
      boundaryColourRow colour (G.boundaryAssignedCopies assigned) c).card % 2 =
      (∑ l ∈ S, boundaryAssignedTarget labels merge assigned target l) % 2 := by
  let C : G.ColouringOn univ q := ⟨fun e => colour e, (G.onEdgesEmbedding univ).properColoring proper⟩
  have hfull (v : V) (hv : labels v = none) : c ∈ C.coloursAt v := by
    apply C.coverage_of_full_degree _ c
    rw [G.onEdges_degree, inter_univ]
    exact full v hv
  have hprior (i : Fin k) : C.coveredCount c (univ.filter (fun v => labels v = some i)) % 2 = target i % 2 := by
    have heq : C.coveredCount c (univ.filter (fun v => labels v = some i)) =
        G.boundaryCoverCount labels colour c i := by
      unfold ColouringOn.coveredCount boundaryCoverCount
      congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and, C.mem_coloursAt]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨e, h, hc⟩
        exact ⟨e.val, h, hc⟩
      · rintro ⟨e, h, hc⟩
        exact ⟨⟨e, mem_univ _⟩, h, hc⟩
    rw [heq]
    exact prior i
  have hpar := C.crossingColourCopies_assigned_parity c labels merge assigned target S fixed hfull (fun i => by
    convert hprior i using 2
    apply congrArg (C.coveredCount c)
    ext v
    simp)
  have hrow : C.crossingColourCopies (boundaryAssignedShore assigned S) c =
      G.cutEdges (boundaryAssignedShore assigned S) ∩ boundaryColourRow colour (G.boundaryAssignedCopies assigned) c := by
    ext e
    rw [C.mem_crossingColourCopies, mem_inter, boundaryColourRow, mem_filter, boundaryAssignedCopies, mem_filter]
    constructor
    · rintro ⟨he, _, hc⟩
      refine ⟨he, ⟨mem_univ _, ?_⟩, hc⟩
      have hmem := G.mem_cutEdges.mp he
      intro heq
      simp [boundaryAssignedShore, heq] at hmem
    · rintro ⟨he, _, hc⟩
      exact ⟨he, mem_univ _, hc⟩
  rw [hrow, ← Nat.cast_sum] at hpar
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hpar

variable {k q : ℕ}

/-- The selected colours, cut data, and exact separated circuit lists of the
same moved graph. The record premises also identify every locked vertex. -/
structure BoundarySelectedPairs (labels : V → Option (Fin k)) (merge : Fin k → L)
    (initial : V → L) (heavy : Finset V) (colour : E → Fin q) (marked leaf : Finset (Fin q))
    (target : Fin k → ℕ) (μ : ℕ) where
  requirements : Finset (V × L)
  pool : Finset (Fin q)
  selected : Finset (Fin q)
  encoding : L ↪ Fin 5
  kind : Option Bool
  pair : BoundaryPairKind kind × Bool ≃ (univ.filter (fun l =>
    boundaryAssignedTarget labels merge (boundaryReassign initial requirements) target l % 2 = 1)).map encoding
  requirements_small : requirements.card ≤ boundaryRecordLimit
  locked_heavy : requirements.image Prod.fst ⊆ heavy
  pool_large : 3 * boundaryReserveFraction * (q : ℚ) ≤ pool.card
  pool_records : ∀ x ∈ pool, requirements ⊆ G.boundaryGraphRecord initial heavy colour x ∧
    x ∉ marked ∧ x ∉ leaf
  pool_avoids_locked_copies : ∀ e ∈ G.insideEdges (requirements.image Prod.fst), colour e ∉ pool
  selected_subset : selected ⊆ pool
  selected_third : pool.card ≤ 3 * selected.card
  selected_large : boundaryReserveFraction * (q : ℚ) ≤ selected.card
  fixed_labels : ∀ v i, labels v = some i → boundaryReassign initial requirements v = merge i
  selected_degree : ∀ u, ((G.boundaryCrossingAt (boundaryReassign initial requirements)
    (univ.filter fun e => colour e ∈ selected) u).card : ℚ) ≤
      3 * boundarySwitchWeight * selected.card + (μ : ℚ) * boundaryRecordLimit
  row_parity : ∀ c ∉ marked, ∀ side : Fin 5 → Bool,
    let moved := boundaryReassign initial requirements
    let real := G.boundaryAssignedCopies moved
    ((G.onEdges (boundaryColourRow colour real c)).cutEdges
      (univ.filter (fun v => side (encoding (moved v)) = true))).card % 2 =
        (∑ l ∈ univ.filter (fun l => side (encoding l) = true), boundaryAssignedTarget labels merge moved target l) % 2
  circuits : ∀ c ∈ selected,
    let moved := boundaryReassign initial requirements
    let real := G.boundaryAssignedCopies moved
    let pin (t : BoundaryPairKind kind) (b : Bool) := (pair (t, b)).val
    ∃ cs : List (Circuit (system (G.boundaryCircuitSystem (encoding ∘ moved)) pin q)),
      (cs.map Circuit.edges).sum = (classEdges (T := BoundaryPairKind kind) (boundaryColourRow colour real c) c).val ∧
      ∀ C ∈ cs, ∀ a b : BoundaryPairKind kind,
        (Sum.inr (a, c) : AuxEdge E (BoundaryPairKind kind) q) ∈ C.edges →
        (Sum.inr (b, c) : AuxEdge E (BoundaryPairKind kind) q) ∈ C.edges → a = b

set_option maxHeartbeats 1000000 in
/-- First lock and move the recorded exceptional vertices, then select the
common pairing on the moved graph and retain the corresponding colour class. -/
theorem boundary_prepare_selected_pairs {μ : ℕ} (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hq : 0 < q) (labels : V → Option (Fin k)) (merge : Fin k → L)
    (initial : V → L) (heavy : Finset V) (colour : E → Fin q) (proper : G.ProperColoring colour)
    (cap : G.maxMultiplicity ≤ μ) (smallLabels : Fintype.card L ≤ 5)
    (hheavy : ∑ u ∈ heavy, (G.boundaryCrossingAt initial univ u).card ≤ 120000 * q)
    (hlight : ∀ u ∉ heavy, ((G.boundaryCrossingAt initial univ u).card : ℚ) ≤
      10001 * boundaryEdgeFraction * (q : ℚ))
    (heavy_exceptional : ∀ v ∈ heavy, labels v = none)
    (initial_fixed : ∀ v i, labels v = some i → initial v = merge i)
    (full : ∀ u, labels u = none → G.degree u = q)
    (marked leaf : Finset (Fin q)) (hmark : marked.card ≤ 3) (hleaf : (leaf.card : ℚ) ≤ boundaryEdgeFraction * q)
    (target : Fin k → ℕ)
    (prior : ∀ c ∉ marked, ∀ i, G.boundaryCoverCount labels colour c i % 2 = target i % 2) :
    Nonempty (G.BoundarySelectedPairs labels merge initial heavy colour marked leaf target μ) := by
  obtain ⟨A, pool, hA, locked, pool_size, records, avoided, choose⟩ :=
    G.boundaryGraph_prepare_low_crossing_degree hμ hD initial heavy colour proper cap smallLabels
      hheavy hlight marked leaf hmark hleaf
  let moved := boundaryReassign initial A
  let weight := boundaryAssignedTarget labels merge moved target
  let code := boundary_five_label_embedding L smallLabels
  let real := G.boundaryAssignedCopies moved
  have fixed (v : V) (i : Fin k) (hi : labels v = some i) : moved v = merge i := by
    refine (boundaryReassign_notMem initial A (u := v) ?_).trans (initial_fixed v i hi)
    intro hv
    exact Option.some_ne_none i (hi.symm.trans (heavy_exceptional v (locked hv)))
  have hcut (c : Fin q) (hc : c ∉ marked) (S : Finset L) :
      (G.cutEdges (boundaryAssignedShore moved S) ∩ boundaryColourRow colour real c).card % 2 =
        (∑ l ∈ S, weight l) % 2 :=
    G.boundary_assigned_colour_cut_parity labels merge moved target colour proper fixed full c (prior c hc) S
  have heven : Even (∑ l, weight l) := by
    have lower : (0 : ℚ) < 3 * boundaryReserveFraction * (q : ℚ) := by positivity [boundaryReserveFraction_pos]
    obtain ⟨c, hc⟩ := card_pos.mp (by exact_mod_cast lower.trans_le pool_size : 0 < pool.card)
    have h := hcut c (records c hc).2.1 univ
    have hshore : boundaryAssignedShore moved univ = (univ : Finset V) := by simp [boundaryAssignedShore]
    have hwhole : G.cutEdges (univ : Finset V) = ∅ := by
      ext e
      simp [G.mem_cutEdges]
    rw [hshore, hwhole, empty_inter, card_empty, Nat.zero_mod] at h
    exact Nat.even_iff.mpr h.symm
  have hcross : ∀ e ∈ real, moved (G.tail e) ≠ moved (G.head e) := fun e he =>
    (G.mem_boundaryAssignedCopies moved (e := e)).mp he
  obtain ⟨kind, pair, selected, sub, third, cs⟩ := G.boundary_prepare_encoded_pairs code moved colour proper real
    hcross pool weight heven (fun c hc S => by
      have hshore : (univ.filter (fun v => moved v ∈ S)) = boundaryAssignedShore moved S := by
        ext v
        simp [boundaryAssignedShore]
      rw [hshore]
      exact hcut c (records c hc).2.1 S)
  obtain ⟨large, degree⟩ := choose selected sub third
  refine ⟨⟨A, pool, selected, code, kind, pair, hA, locked, pool_size, records, avoided, sub, third, large,
    fixed, degree, ?_, cs⟩⟩
  intro c hc side
  dsimp only
  let S : Finset L := univ.filter (fun l => side (code l) = true)
  have hshore : (univ.filter (fun v => side (code (moved v)) = true)) = boundaryAssignedShore moved S := by
    ext v
    simp [boundaryAssignedShore, S]
  rw [hshore, G.boundary_onEdges_cut_card]
  exact hcut c hc S

set_option maxHeartbeats 800000 in
/-- Run the exact selected-pair preparation from the strongest-link assignment
on the detached graph. -/
theorem boundary_selected_pairs {μ : ℕ} (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hq : 0 < q) (k1 : 1 ≤ k) (k5 : k ≤ 5) (labels : V → Option (Fin k))
    (full : ∀ u, labels u = none → G.degree u = q)
    (low : ∀ v, labels v ≠ none → (G.degree v : ℚ) ≤ boundaryEdgeFraction * q)
    (cap : G.maxMultiplicity ≤ μ)
    (small : (μ : ℚ) * (univ.filter fun v => labels v = none).card ≤ boundaryEdgeFraction * q)
    (colour : E → Fin q) (proper : G.ProperColoring colour)
    (marked leaf : Finset (Fin q)) (hmark : marked.card ≤ 3) (hleaf : (leaf.card : ℚ) ≤ boundaryEdgeFraction * q)
    (target : Fin k → ℕ)
    (prior : ∀ c ∉ marked, ∀ i, G.boundaryCoverCount labels colour c i % 2 = target i % 2) :
    ∃ main : V → Fin k,
      (∀ u j, G.boundaryLinkWeight labels q u j ≤ G.boundaryLinkWeight labels q u (main u)) ∧
      (∀ u, labels u = none → 1 / (2 * (k : ℝ)) ≤ G.boundaryLinkWeight labels q u (main u)) ∧
      Nonempty (G.BoundarySelectedPairs labels
        (G.boundaryComponent labels boundaryEdgeFraction q)
        (G.boundaryAssignment labels boundaryEdgeFraction q main)
        (G.boundaryHeavyVertices labels boundaryEdgeFraction q main) colour marked leaf target μ) := by
  have half : boundaryEdgeFraction ≤ 1 / 2 := by
    unfold boundaryEdgeFraction boundarySwitchWeight
    linarith only [boundaryReserveFraction_le_one]
  obtain ⟨main, best, mainLower, heavy, light⟩ := G.boundary_exists_combined_assignment labels
    boundaryEdgeFraction q boundaryEdgeFraction_pos half k1 k5 hq full low cap small
  refine ⟨main, best, mainLower, G.boundary_prepare_selected_pairs hμ hD hq labels _ _ _ colour proper cap
    ((G.card_boundaryComponents_le labels boundaryEdgeFraction q).trans k5) heavy light ?_ ?_ full
    marked leaf hmark hleaf target prior⟩
  · intro v hv
    exact (mem_filter.mp (G.boundaryHeavyVertices_subset labels boundaryEdgeFraction q main hv)).2
  · intro v i hi
    exact G.boundaryAssignment_of_label labels boundaryEdgeFraction q main hi

#audit_mathlib_axioms boundary_assigned_colour_cut_parity
#audit_mathlib_axioms boundary_prepare_selected_pairs
#audit_mathlib_axioms boundary_selected_pairs

end Stiebitz.Multigraph
