import Upstream.BoundaryCircuitRepair
import Overfull.FiveMatchAugment

/-! The real and auxiliary copies in Appendix B, with the same actual
endpoints as the upstream circuit system. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

open Overfull ContractCircuit ColorCircuits BoundaryAugment

variable {V E L T : Type} (G : Multigraph V E)

/-- Each auxiliary type uses its own two physical ports. Each colour
supplies one separately named edge copy of this type. -/
def boundaryAuxiliaryGraph (T : Type) (q : ℕ) : Multigraph (AuxPort V T) (AuxEdge E T q) where
  tail := Sum.elim (fun e => .inl (G.tail e)) (fun e => .inr (e.1, false))
  head := Sum.elim (fun e => .inl (G.head e)) (fun e => .inr (e.1, true))
  loopless := fun e => by
    cases e with
    | inl e => exact fun h => G.loopless e (Sum.inl.inj h)
    | inr e => exact fun h => Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj h))

/-- Label the actual vertices and two ports of each auxiliary type. -/
def boundaryAuxiliaryLabel (label : V → L) (pin : T → Bool → L) : AuxPort V T → L :=
  Sum.elim label fun p => pin p.1 p.2

/-- The augmentation keeps the orientation of every edge copy and is exactly
the quotient system used by the checked circuit-colouring lemmas. -/
theorem boundaryAuxiliary_system (label : V → L) (pin : T → Bool → L) (q : ℕ) :
    (G.boundaryAuxiliaryGraph T q).boundaryCircuitSystem (boundaryAuxiliaryLabel label pin) =
      system (G.boundaryCircuitSystem label) pin q := by
  unfold boundaryCircuitSystem system
  congr <;> funext e <;> cases e <;> rfl

/-- Every auxiliary copy of a type carries its own colour index. -/
def boundaryAuxiliaryColour {q : ℕ} (colour : E → Fin q) : AuxEdge E T q → Fin q :=
  Sum.elim colour Prod.snd

theorem boundaryAuxiliary_proper {q : ℕ} {colour : E → Fin q} (hp : G.ProperColoring colour) :
    (G.boundaryAuxiliaryGraph T q).ProperColoring (boundaryAuxiliaryColour (T := T) colour) := by
  intro e f hne hadj heq
  obtain ⟨u, hu, hv⟩ := hadj
  rcases u with u | u <;> rcases e with e | e <;> rcases f with f | f <;>
    simp only [boundaryAuxiliaryGraph, Incides, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, or_false] at hu hv <;> try contradiction
  · exact hp (fun h => hne (congrArg Sum.inl h)) ⟨u, hu, hv⟩ heq
  · have ht : e.1 = f.1 :=
      (hu.elim (congrArg Prod.fst) (congrArg Prod.fst)).trans
        (hv.elim (congrArg Prod.fst) (congrArg Prod.fst)).symm
    exact hne (congrArg Sum.inr (Prod.ext ht heq))

variable [Fintype T]

/-- Keep all real crossing copies and all private auxiliary sheets. -/
noncomputable def boundaryAugmentedCopies (real : Finset E) (q : ℕ) : Finset (AuxEdge E T q) :=
  (real.map Function.Embedding.inl).disjUnion (univ.map Function.Embedding.inr) (by
    apply disjoint_left.mpr
    rintro e he hf
    obtain ⟨a, _, rfl⟩ := mem_map.mp he
    obtain ⟨b, _, h⟩ := mem_map.mp hf
    exact Sum.inr_ne_inl h)

theorem mem_boundaryAugmentedCopies_inl (real : Finset E) (q : ℕ) (e : E) :
    (Sum.inl e : AuxEdge E T q) ∈ boundaryAugmentedCopies real q ↔ e ∈ real := by
  simp [boundaryAugmentedCopies, Finset.mem_map]

theorem mem_boundaryAugmentedCopies_inr (real : Finset E) (q : ℕ) (e : T × Fin q) :
    (Sum.inr e : AuxEdge E T q) ∈ boundaryAugmentedCopies real q := by
  simp [boundaryAugmentedCopies, Finset.mem_map]

/-- A row on the augmented physical graph is the actual real row plus one
copy of each auxiliary type. -/
theorem boundaryAugmentedCopies_filter_colour (real : Finset E) {q : ℕ} (colour : E → Fin q) (i : Fin q) :
    ((boundaryAugmentedCopies (T := T) real q).filter
      (fun e => boundaryAuxiliaryColour colour e = i)) =
      classEdges (T := T) (real.filter (fun e => colour e = i)) i := by
  ext e
  rw [mem_filter]
  cases e with
  | inl e =>
    rw [mem_boundaryAugmentedCopies_inl, class_inl, mem_filter]
    rfl
  | inr e =>
    obtain ⟨t, j⟩ := e
    rw [class_inr]
    exact and_iff_right (mem_boundaryAugmentedCopies_inr real q (t, j))

theorem boundaryAugmentedCopies_val (real : Finset E) (q : ℕ) :
    (boundaryAugmentedCopies (T := T) real q).val = full (T := T) q real.val := by
  change real.val.map Sum.inl + (univ : Finset (T × Fin q)).val.map Sum.inr = _
  unfold full
  congr 1
  change ((univ : Finset (T × Fin q)).map (Function.Embedding.inr : T × Fin q ↪ AuxEdge E T q)).val = _
  rw [← sum_multiset_singleton, sum_map, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  let f : Fin q ↪ AuxEdge E T q :=
    ⟨fun i => Sum.inr (t, i), fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩
  change (∑ i : Fin q, {f i}) = ((univ : Finset (Fin q)).map f).val
  rw [← sum_multiset_singleton, sum_map]

/-- Split a finite inventory along its actual edge-colour map. -/
private theorem boundary_inventory_by_colour {E : Type} (all : Finset E) {q : ℕ}
    (colour : E → Fin q) (palette : Finset (Fin q)) (h : ∀ e ∈ all, colour e ∈ palette) :
    all.val = ∑ i ∈ palette, (all.filter (fun e => colour e = i)).val := by
  simp_rw [← sum_multiset_singleton]
  exact (sum_fiberwise_of_maps_to h (fun e => ({e} : Multiset E))).symm

theorem boundaryAugmentedCopies_marked_val (real : Finset E) {q : ℕ} (colour : E → Fin q)
    (marked : Finset (Fin q)) :
    ((boundaryAugmentedCopies (T := T) real q).filter
      (fun e => boundaryAuxiliaryColour colour e ∈ marked)).val =
      ∑ i ∈ marked, (classEdges (T := T) (real.filter (fun e => colour e = i)) i).val := by
  let all := boundaryAugmentedCopies (T := T) real q
  let c := boundaryAuxiliaryColour (T := T) colour
  let mark := all.filter (fun e => c e ∈ marked)
  change mark.val = _
  rw [boundary_inventory_by_colour mark c marked (fun e h => (mem_filter.mp h).2)]
  apply sum_congr rfl
  intro i hi
  rw [← boundaryAugmentedCopies_filter_colour real colour i]
  congr 1
  ext e
  simp only [mark, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, show boundaryAuxiliaryColour colour e ∈ marked from h.2.symm ▸ hi⟩, h.2⟩⟩



variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The cut used by the circuit library is the inherited multigraph cut. -/
theorem boundaryCircuit_cut_card (label : V → L) (copies : Finset E) (side : L → Bool) :
    (RepairClasses.cut (G.boundaryCircuitSystem label) copies.val side).card =
      ((G.onEdges copies).cutEdges (univ.filter (fun v => side (label v) = true))).card := by
  rw [G.inventoryCut_card]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro e _
  unfold boundaryCircuitSystem
  rw [G.mem_cutEdges]
  cases ha : side (label (G.tail e)) <;> cases hb : side (label (G.head e)) <;> simp [ha, hb]

private theorem boundaryCircuit_portDegree_le (label : V → L) (copies : Finset E)
    (side : L → Bool) (p : Port L V) :
    (((RepairClasses.cut (G.boundaryCircuitSystem label) copies.val side).filter
      (Hits (G.boundaryCircuitSystem label) p))).card ≤
      (G.onEdges copies).cutDegree (univ.filter (fun v => side (label v) = true)) p.2 := by
  rw [G.inventoryCutDegree]
  apply Multiset.card_le_card
  apply Multiset.le_filter.mpr
  refine ⟨(Multiset.filter_le _ _).trans (Multiset.filter_le _ _), ?_⟩
  intro e he
  obtain ⟨hb, hp⟩ := Multiset.mem_filter.mp he
  obtain ⟨_, hcross⟩ := Multiset.mem_filter.mp hb
  refine ⟨?_, G.boundaryCircuit_hits_incides label p e hp⟩
  rw [G.mem_cutEdges]
  change side (label (G.tail e)) ≠ side (label (G.head e)) at hcross
  cases ha : side (label (G.tail e)) <;> cases hb : side (label (G.head e)) <;>
    simp_all

private theorem boundaryCircuit_portSlack (label : V → L) (copies : Finset E)
    (side : L → Bool) (v : V) :
    ContractCircuit.slack (G.boundaryCircuitSystem label) copies.val side
      (portMark (G.boundaryCircuitSystem label) (label v, v)) =
      (G.onEdges copies).endpointCutSlack (univ.filter (fun w => side (label w) = true)) v := by
  rw [G.boundaryCircuit_slack, ← G.inventorySlack_eq_endpointCutSlack]
  unfold inventorySlack
  have hcut : G.cutEdges (univ.filter (fun w => side (label w) = true)) ∩ copies =
      copies.filter (fun e => e ∈ G.cutEdges (univ.filter (fun w => side (label w) = true))) := by
    ext e
    simp [and_comm]
  have hfilter : copies.filter (fun e =>
      e ∈ G.cutEdges (univ.filter (fun w => side (label w) = true)) ∧
        portMark (G.boundaryCircuitSystem label) (label v, v) e = true) =
      copies.filter (fun e =>
        e ∈ G.cutEdges (univ.filter (fun w => side (label w) = true)) ∧ G.Incides v e) := by
    ext e
    rw [mem_filter, mem_filter, and_congr_right_iff]
    intro _
    rw [and_congr_right_iff]
    intro _
    simp only [portMark, Bool.or_eq_true, decide_eq_true_eq]
    exact G.boundaryCircuit_hits label v e
  rw [hcut, Finset.filter_filter, hfilter]
  rfl

/-- The original label-cut bounds imply Euler parity and port admissibility on
the actual augmented copy inventory. The auxiliary-type parity refers to the
same pairing as the retained colour classes. -/
theorem boundaryAuxiliary_valid
    (label : V → L) (pin : T → Bool → L) (q : ℕ) (real : Finset E) (target : (L → Bool) → ℕ)
    (types : ∀ s, (splitTypes pin s).card % 2 = target s % 2)
    (rows : ∀ s, ((G.onEdges real).cutEdges (univ.filter (fun v => s (label v) = true))).card % 2 =
      (q * target s) % 2)
    (degree : ∀ v, (G.onEdges real).degree v ≤ q)
    (odd : ∀ s, target s % 2 = 1 →
      q ≤ ((G.onEdges real).cutEdges (univ.filter (fun v => s (label v) = true))).card)
    (even : ∀ s, target s % 2 = 0 → ∀ v,
      2 * (G.onEdges real).cutDegree (univ.filter (fun w => s (label w) = true)) v ≤
        ((G.onEdges real).cutEdges (univ.filter (fun w => s (label w) = true))).card) :
    EvenCuts ((G.boundaryAuxiliaryGraph T q).boundaryCircuitSystem (boundaryAuxiliaryLabel label pin))
      (boundaryAugmentedCopies (T := T) real q).val ∧
    Admissible ((G.boundaryAuxiliaryGraph T q).boundaryCircuitSystem (boundaryAuxiliaryLabel label pin))
      (boundaryAugmentedCopies (T := T) real q).val := by
  rw [G.boundaryAuxiliary_system, boundaryAugmentedCopies_val]
  apply BoundaryAugment.valid _ _ _ _ target types
  · simpa only [G.boundaryCircuit_cut_card label real] using rows
  · intro s p
    exact (G.boundaryCircuit_portDegree_le label real s p).trans
      (((G.onEdges real).cutDegree_le_degree _ _).trans (degree p.2))
  · simpa only [G.boundaryCircuit_cut_card label real] using odd
  · intro s hs p
    rw [G.boundaryCircuit_cut_card label real]
    exact (Nat.mul_le_mul_left 2 (G.boundaryCircuit_portDegree_le label real s p)).trans (even s hs p.2)



open private cut_count from Overfull.RepairClasses

private theorem boundary_inherited_even_cut (label : V → L) (copies : Finset E)
    (h : EvenCuts (G.boundaryCircuitSystem label) copies.val) (side : L → Bool) :
    Even (((G.onEdges copies).cutEdges (univ.filter (fun v => side (label v) = true))).card) := by
  have hcut := h side
  rw [cut_count, G.boundaryCircuit_cut_card label copies] at hcut
  exact_mod_cast hcut

omit [Fintype E] in
private theorem boundary_cutDegree_le_palette {q : ℕ} (colour : E → Fin q)
    (hp : G.ProperColoring colour) (copies : Finset E) (shore : Finset V) (v : V)
    (palette : Finset (Fin q)) (hpalette : ∀ e ∈ copies, colour e ∈ palette) :
    (G.onEdges copies).cutDegree shore v ≤ palette.card := by
  let incident := (G.onEdges copies).incidentEdges v
  let c : ↥copies → Fin q := fun e => colour e
  have inj : Set.InjOn c incident := by
    intro e he f hf eq
    by_contra ne
    exact hp (fun h => ne (Subtype.ext h))
      ⟨v, (G.onEdges copies).mem_incidentEdges.mp he, (G.onEdges copies).mem_incidentEdges.mp hf⟩ eq
  have subset : incident.image c ⊆ palette := by
    intro i hi
    obtain ⟨e, _, rfl⟩ := mem_image.mp hi
    exact hpalette e e.property
  have h := card_le_card subset
  rw [card_image_of_injOn inj] at h
  exact ((G.onEdges copies).cutDegree_le_degree shore v).trans h

open private even_filter_inventory_sum from Upstream.BoundaryCircuitRepair

/-- Form the marked union, derive its even cuts by subtracting the unmarked
classes from the full augmented inventory, and select physical repair
copies. The same auxiliary type is used in every row, even when a row was
not retained for the reserve. -/
theorem boundaryAuxiliary_repaired_decomposition [Fintype L] [DecidableEq L]
    (label : V → L) (pin : T → Bool → L) (anchor : L) (hsmall : Fintype.card L ≤ 5)
    {q : ℕ} (real : Finset E) (colour : E → Fin q) (proper : G.ProperColoring colour)
    (marked : Finset (Fin q)) (hmark : marked.card ≤ 3)
    (cross : ∀ e ∈ real, label (G.tail e) ≠ label (G.head e))
    (hpin : ∀ t, pin t false ≠ pin t true)
    (target : (L → Bool) → ℕ)
    (types : ∀ s, (splitTypes pin s).card % 2 = target s % 2)
    (rows : ∀ s, ((G.onEdges real).cutEdges (univ.filter (fun v => s (label v) = true))).card % 2 =
      (q * target s) % 2)
    (degree : ∀ v, (G.onEdges real).degree v ≤ q)
    (odd : ∀ s, target s % 2 = 1 →
      q ≤ ((G.onEdges real).cutEdges (univ.filter (fun v => s (label v) = true))).card)
    (even : ∀ s, target s % 2 = 0 → ∀ v,
      2 * (G.onEdges real).cutDegree (univ.filter (fun w => s (label w) = true)) v ≤
        ((G.onEdges real).cutEdges (univ.filter (fun w => s (label w) = true))).card)
    (rowParity : ∀ i ∉ marked, ∀ s,
      ((G.onEdges (real.filter (fun e => colour e = i))).cutEdges
        (univ.filter (fun v => s (label v) = true))).card % 2 = target s % 2) :
    let A := system (G.boundaryCircuitSystem label) pin q
    let all := boundaryAugmentedCopies (T := T) real q
    let augColour := boundaryAuxiliaryColour (T := T) colour
    let markedCopies := all.filter (fun e => augColour e ∈ marked)
    let classes := fun i => classEdges (T := T) (real.filter (fun e => colour e = i)) i
    ∃ (chosen : Finset (Fin q)) (repaired : Finset (AuxEdge E T q)),
      Disjoint marked chosen ∧ chosen.card ≤ 120 ∧
      repaired.val = markedCopies.val + ∑ i ∈ chosen, (classes i).val ∧
      all.val = repaired.val + ∑ i ∈ markedᶜ \ chosen, (classes i).val ∧
      ∃ (circuits : List (Circuit A))
        (residual : Finset (AuxEdge E T q)),
        (circuits.map Circuit.edges).sum + residual.val = repaired.val ∧
        (residual = ∅ ∨ FiveActual.ExceptionalOn A univ residual) := by
  classical
  let Aug := G.boundaryAuxiliaryGraph T q
  let lab := boundaryAuxiliaryLabel label pin
  let all := boundaryAugmentedCopies (T := T) real q
  let c := boundaryAuxiliaryColour (T := T) colour
  let mark := all.filter (fun e => c e ∈ marked)
  let classes := fun i => classEdges (T := T) (real.filter (fun e => colour e = i)) i
  have hProper : Aug.ProperColoring c := G.boundaryAuxiliary_proper proper
  have hvalid := G.boundaryAuxiliary_valid label pin q real target types rows degree odd even
  have hclass (i : Fin q) : all.filter (fun e => c e = i) = classes i :=
    boundaryAugmentedCopies_filter_colour real colour i
  have hsplit : all.val = mark.val + ∑ i ∈ markedᶜ, (classes i).val := by
    have hAll := boundary_inventory_by_colour all c univ (fun _ _ => mem_univ _)
    simp_rw [hclass] at hAll
    have hMark : mark.val = ∑ i ∈ marked, (classes i).val :=
      boundaryAugmentedCopies_marked_val real colour marked
    rw [hMark, sum_add_sum_compl]
    exact hAll
  have hcutEven (i : Fin q) (hi : i ∈ markedᶜ) (S : Finset L) :
      Even (((Aug.onEdges (classes i)).cutEdges (univ.filter (fun w => lab w ∈ S))).card) := by
    have hc : EvenCuts (Aug.boundaryCircuitSystem lab) (classes i).val := by
      rw [G.boundaryAuxiliary_system]
      apply BoundaryAugment.class_even
      intro side
      rw [G.boundaryCircuit_cut_card label, types]
      exact rowParity i (mem_compl.mp hi) side
    let side (l : L) := decide (l ∈ S)
    simpa only [side, decide_eq_true_eq] using Aug.boundary_inherited_even_cut lab (classes i) hc side
  have hMarkEven (S : Finset L) : Even (((Aug.onEdges mark).cutEdges
      (univ.filter (fun v => lab v ∈ S))).card) := by
    let side (l : L) := decide (l ∈ S)
    let shore : Finset (AuxPort V T) := univ.filter (fun v => lab v ∈ S)
    let pred := fun e => e ∈ Aug.cutEdges shore
    have hEvenAll : Even (((Aug.onEdges all).cutEdges shore).card) := by
      simpa only [side, decide_eq_true_eq, shore] using
        Aug.boundary_inherited_even_cut lab all hvalid.1 side
    have hEvenAll' : Even (all.val.filter pred).card := by
      rw [Aug.inventoryCut_card] at hEvenAll
      exact hEvenAll
    have hEvenRest : Even (((∑ i ∈ markedᶜ, (classes i).val)).filter pred).card := by
      apply even_filter_inventory_sum
      intro i hi
      have h := hcutEven i hi S
      rw [Aug.inventoryCut_card] at h
      exact h
    rw [hsplit, Multiset.filter_add, Multiset.card_add, Nat.even_iff] at hEvenAll'
    rw [Nat.even_iff] at hEvenRest
    rw [Aug.inventoryCut_card]
    change Even (mark.val.filter pred).card
    rw [Nat.even_iff]
    omega
  have hMarkDegree (S : Finset L) (v : AuxPort V T) :
      (Aug.onEdges mark).cutDegree (univ.filter (fun w => lab w ∈ S)) v ≤ 3 :=
    (Aug.boundary_cutDegree_le_palette c hProper mark _ v marked (fun e h => (mem_filter.mp h).2)).trans hmark
  have hClassGood (i : Fin q) (hi : i ∈ markedᶜ) (S : Finset L) (v : AuxPort V T) :
      0 ≤ (Aug.onEdges (classes i)).endpointCutSlack (univ.filter (fun w => lab w ∈ S)) v ∧
      Even ((Aug.onEdges (classes i)).endpointCutSlack (univ.filter (fun w => lab w ∈ S)) v) := by
    let shore : Finset (AuxPort V T) := univ.filter (fun w => lab w ∈ S)
    let J := Aug.onEdges (classes i)
    have hdeg : J.cutDegree shore v ≤ 1 := by
      have hb := Aug.boundary_cutDegree_le_palette c hProper (classes i) shore v {i} (by
        intro e he
        rw [← hclass i, mem_filter] at he
        exact mem_singleton.mpr he.2)
      simpa only [card_singleton] using hb
    have hle := J.cutDegree_le_cut shore v
    obtain ⟨m, hm⟩ := hcutEven i hi S
    change (J.cutEdges shore).card = m + m at hm
    change 0 ≤ ((J.cutEdges shore).card : ℤ) - 2 * J.cutDegree shore v ∧
      Even (((J.cutEdges shore).card : ℤ) - 2 * J.cutDegree shore v)
    exact ⟨by omega, ⟨(m : ℤ) - J.cutDegree shore v, by omega⟩⟩
  have hCrossAll : ∀ e ∈ all, lab (Aug.tail e) ≠ lab (Aug.head e) := by
    intro e he
    cases e with
    | inl e => exact cross e ((mem_boundaryAugmentedCopies_inl real q e).mp he)
    | inr e => exact hpin e.1
  have hWhole (S : Finset L) (v : AuxPort V T) :
      0 ≤ (Aug.onEdges all).endpointCutSlack (univ.filter (fun w => lab w ∈ S)) v := by
    let side (l : L) := decide (l ∈ S)
    have hv := hvalid.2 side (lab v, v)
    rw [Aug.boundaryCircuit_portSlack lab all] at hv
    simpa only [side, decide_eq_true_eq] using hv
  obtain ⟨chosen, repaired, hsub, hsize, hRepair, hRest, circuits, residual, hc, hres⟩ :=
    Aug.boundaryCircuit_repaired_decomposition lab anchor hsmall all mark markedᶜ classes hsplit
      hCrossAll hMarkEven hMarkDegree hClassGood hcutEven hWhole
  refine ⟨chosen, repaired, disjoint_compl_right.mono_right hsub, hsize, hRepair, hRest, ?_⟩
  change ∃ (cs : List (Circuit (system (G.boundaryCircuitSystem label) pin q)))
    (res : Finset (AuxEdge E T q)), (cs.map Circuit.edges).sum + res.val = repaired.val ∧
      (res = ∅ ∨ FiveActual.ExceptionalOn (system (G.boundaryCircuitSystem label) pin q) univ res)
  rw [← G.boundaryAuxiliary_system]
  exact ⟨circuits, residual, hc, hres⟩

#audit_mathlib_axioms boundaryAuxiliary_repaired_decomposition

end Stiebitz.Multigraph
