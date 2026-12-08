import Upstream.BoundaryAuxiliarySurgery
import StiebitzOverfull.BoundaryRecolouringBounds

/-! The crossing-colouring stage of Appendix B, from the post-assignment
cut conditions and the common-pairing reserve to the edge-return margins. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

open Overfull ContractCircuit ColorCircuits BoundaryAugment FiveInventory

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E)

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem boundary_palette_increase {q : ℕ} (real : Finset E) (colour : E → Fin q)
    (proper : G.ProperColoring colour) {Q keep : Finset (Fin q)} (v : V) :
    ((real.filter (fun e => colour e ∈ Q)).filter (G.Incides v)).card ≤
      ((real.filter (fun e => colour e ∈ keep)).filter (G.Incides v)).card + (Q \ keep).card := by
  classical
  let R (S : Finset (Fin q)) := (real.filter (fun e => colour e ∈ S)).filter (G.Incides v)
  have hsub : R Q ⊆ R keep ∪ R (Q \ keep) := by
    intro e he
    obtain ⟨he, hi⟩ := mem_filter.mp he
    obtain ⟨hr, hq⟩ := mem_filter.mp he
    by_cases hk : colour e ∈ keep
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hr, hk⟩, hi⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hr, mem_sdiff.mpr ⟨hq, hk⟩⟩, hi⟩)
  have inj : Set.InjOn colour (R (Q \ keep)) := by
    intro e he f hf same
    by_contra ne
    exact proper ne ⟨v, (mem_filter.mp he).2, (mem_filter.mp hf).2⟩ same
  have his : (R (Q \ keep)).image colour ⊆ Q \ keep := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (mem_filter.mp he).1).2
  have hc := card_le_card his
  rw [card_image_of_injOn inj] at hc
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))

set_option maxHeartbeats 1800000 in
theorem boundary_core_crossing {q μ : ℕ}
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (label : V → Fin 5) (r : Option Bool) (pin : BoundaryPairKind r → Bool → Fin 5)
    (real : Finset E) (colour : E → Fin q) (proper : G.ProperColoring colour)
    (marked retained : Finset (Fin q)) (hmark : marked.card ≤ 3)
    (cross : ∀ e ∈ real, label (G.tail e) ≠ label (G.head e))
    (split : ∀ t, pin t false ≠ pin t true)
    (separated : ∀ c ∈ retained, let A := system (G.boundaryCircuitSystem label) pin q
      ∃ cs : List (Circuit A),
      bag A cs = (classEdges (T := BoundaryPairKind r) (real.filter (fun e => colour e = c)) c).val ∧
      ∀ C ∈ cs, ∀ a b : BoundaryPairKind r,
        (Sum.inr (a, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges →
        (Sum.inr (b, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges → a = b)
    (tgt : (Fin 5 → Bool) → ℕ)
    (types : ∀ s, (splitTypes pin s).card % 2 = tgt s % 2)
    (rows : ∀ s, ((G.onEdges real).cutEdges (univ.filter (fun v => s (label v) = true))).card % 2 =
      (q * tgt s) % 2)
    (deg : ∀ v, (G.onEdges real).degree v ≤ q)
    (odd : ∀ s, tgt s % 2 = 1 → q ≤ ((G.onEdges real).cutEdges
      (univ.filter (fun v => s (label v) = true))).card)
    (even : ∀ s, tgt s % 2 = 0 → ∀ v,
      2 * (G.onEdges real).cutDegree (univ.filter (fun w => s (label w) = true)) v ≤
        ((G.onEdges real).cutEdges (univ.filter (fun w => s (label w) = true))).card)
    (rowParity : ∀ c ∉ marked, ∀ s, ((G.onEdges (real.filter (fun e => colour e = c))).cutEdges
        (univ.filter (fun v => s (label v) = true))).card % 2 = tgt s % 2)
    (hlarge : boundaryReserveFraction * (q : ℚ) ≤ retained.card)
    (hdegree : ∀ v, (((real.filter (fun e => colour e ∈ retained)).filter (G.Incides v)).card : ℚ) ≤
      3 * boundarySwitchWeight * retained.card + (μ : ℚ) * boundaryRecordLimit)
    (zero : IsEmpty (BoundaryPairKind r) →
      let A := system (G.boundaryCircuitSystem label) pin q
      ∀ res : Finset (AuxEdge E (BoundaryPairKind r) q), ∀ cs : List (Circuit A),
      bag A cs + res.val = (boundaryAugmentedCopies (T := BoundaryPairKind r) real q).val →
      FiveActual.Exceptional A res → ∃ c ∈ cs, HasDecomposition A (res.val + c.edges)) :
    ∃ (C : G.ColouringOn real q) (selected : Finset (Fin q)) (d : ℕ),
      retained.card ≤ selected.card ∧
      (∀ v, ((real.filter (fun e => ∃ he : e ∈ real, C.colour ⟨e, he⟩ ∈ selected)).filter
        (G.Incides v)).card ≤ d) ∧
      2 * (d : ℚ) + 82 * boundaryEdgeFraction * (q : ℚ) < retained.card ∧
      ∀ x s, C.coveredCount x (univ.filter (fun v => s (label v) = true)) % 2 = tgt s % 2 := by
  classical
  let T := BoundaryPairKind r
  let A := G.boundaryCircuitSystem label
  let B := system A pin q
  let β : ℚ := 3 * boundarySwitchWeight * retained.card + (μ : ℚ) * boundaryRecordLimit
  have βnonneg : 0 ≤ β := by
    dsimp [β]
    exact add_nonneg (mul_nonneg (mul_nonneg (by decide) (by unfold boundarySwitchWeight; positivity)) (by positivity))
      (by positivity)
  let d₀ := ⌊β⌋₊
  let d := d₀ + 124
  have hβ : (d₀ : ℚ) ≤ β := Nat.floor_le βnonneg
  have dbound : (d : ℚ) ≤ β + 124 := by
    dsimp only [d]
    push_cast
    linarith only [hβ]
  obtain ⟨hall, enough, donorRoom, returns⟩ :=
    boundary_recolouring_margins hμ hD (retained.card : ℚ) (d : ℚ) hlarge dbound
  have hspare : 20 * d₀ + 123 < retained.card := by
    have h : 20 * (d₀ : ℚ) + 123 < retained.card := by
      change 20 * β < (retained.card : ℚ) - 123 at donorRoom
      linarith only [hβ, donorRoom]
    exact_mod_cast h
  have d0cap (v : V) : ((real.filter (fun e => colour e ∈ retained)).filter
      (G.Incides v)).card ≤ d₀ := Nat.le_floor (hdegree v)
  obtain ⟨Q, used, hdis, hsize, hused, _, repair, res, hic, leftover⟩ :=
    G.boundaryAuxiliary_repaired_decomposition label pin 0 (by decide) real colour proper marked hmark
      cross split tgt types rows deg odd even rowParity
  have inventory : bag B repair + res.val =
      ∑ i ∈ marked ∪ Q, (classEdges (T := T) (real.filter (fun e => colour e = i)) i).val := by
    change (repair.map Circuit.edges).sum + res.val = _
    rw [hic, sum_union hdis, hused, boundaryAugmentedCopies_marked_val]
  have native (c : Fin q) (hc : c ∉ marked) :
      HasDecomposition B (classEdges (T := T) (real.filter (fun e => colour e = c)) c).val := by
    apply BoundaryAugment.class_circuits A pin (by decide)
      (real.filter (fun e => colour e = c)) c (G.boundaryColourRow_matching colour proper real label c)
      (fun e he => cross e (mem_filter.mp he).1) split
    intro s
    rw [G.boundaryCircuit_cut_card label, types]
    exact rowParity c hc s
  obtain ⟨selected, lost, cs, hselected, hnew, hlost, hcs, intact⟩ :=
    G.boundaryAuxiliary_surgery label r pin real colour marked retained cross split separated native hmark
      Q hsize repair res inventory leftover d₀ d0cap hspare (fun empty cs => zero empty res cs)
  have hret : retained ⊆ selected := subset_union_right.trans hselected
  have hcard := card_le_card hret
  have markSub : marked ⊆ selected := subset_union_left.trans hselected
  have hdcap (v : V) : ((real.filter (fun e => colour e ∈ selected)).filter
      (G.Incides v)).card ≤ d :=
    (G.boundary_palette_increase real colour proper (Q := selected) (keep := retained) v).trans
      (Nat.add_le_add (d0cap v) hnew)
  have hhall : 16 * d + lost.card ≤ retained.card := by
    have hs : 16 * (d : ℚ) + (124 : ℚ) < retained.card := by linarith only [hall]
    have hs' : 16 * d + 124 < retained.card := by exact_mod_cast hs
    omega
  have henough : 10 * d < selected.card := (show 10 * d < retained.card by exact_mod_cast enough).trans_le hcard
  obtain ⟨C, preserved, _, parity⟩ := G.boundaryAuxiliary_recolour label (by decide) r pin real colour proper
    selected retained lost hret cs hcs intact d hdcap hhall henough tgt types
      (fun x hx => rowParity x (fun hm => hx (markSub hm)))
  refine ⟨C, selected, d, hcard, ?_, returns, ?_⟩
  · intro v
    have h : real.filter (fun e => ∃ he : e ∈ real, C.colour ⟨e, he⟩ ∈ selected) =
        real.filter (fun e => colour e ∈ selected) := by
      ext e
      constructor
      · intro he
        obtain ⟨_, hm, hx⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hm, (preserved ⟨e, hm⟩).mp hx⟩
      · intro he
        obtain ⟨hm, hx⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hm, hm, (preserved ⟨e, hm⟩).mpr hx⟩
    rw [h]
    exact hdcap v
  · intro x s
    rw [C.coveredCount_mod_two]
    let shore := univ.filter (fun v => s (label v) = true)
    let row := real.filter (fun e => ∃ he : e ∈ real, C.colour ⟨e, he⟩ = x)
    have h : C.crossingColourCopies shore x = row.filter (fun e => e ∈ G.cutEdges shore) := by
      ext e
      rw [C.mem_crossingColourCopies, mem_filter]
      simp only [row, mem_filter]
      constructor
      · rintro ⟨hc, hm, hp⟩
        exact ⟨⟨hm, hm, hp⟩, hc⟩
      · rintro ⟨⟨_, hm, hp⟩, hc⟩
        exact ⟨hc, hm, hp⟩
    rw [h, card_def, filter_val, ← G.inventoryCut_card]
    exact parity x s

#audit_mathlib_axioms boundary_core_crossing

end Stiebitz.Multigraph
