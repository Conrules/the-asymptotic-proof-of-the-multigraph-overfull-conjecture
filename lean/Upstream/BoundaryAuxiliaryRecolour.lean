import Upstream.BoundaryAuxiliaryInventory
import Upstream.BoundaryOddPairPaths
import Overfull.FiveFinalBanks
import Overfull.FivePaintedParity
import Overfull.FiveSinglePainting

/-! Repaint the selected crossing copies on their physical endpoints,
and transfer the parity of each auxiliary type back to the real cuts. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

open Overfull ContractCircuit ColorCircuits BoundaryAugment

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype L] (G : Multigraph V E)

/-- After the surgery, Hall pairing and insertion give a proper colouring of
the real crossings. The selected palette is preserved on precisely its
original edge copies and every unselected colour is unchanged. -/
theorem boundaryAuxiliary_recolour
    (label : V → L) (hsmall : Fintype.card L ≤ 5) (r : Option Bool)
    (pin : BoundaryPairKind r → Bool → L) {q : ℕ} (real : Finset E)
    (colour : E → Fin q) (proper : G.ProperColoring colour)
    (selected retained lost : Finset (Fin q)) (hretained : retained ⊆ selected)
    (cs : List (Circuit (system (G.boundaryCircuitSystem label) pin q)))
    (hcs : FiveInventory.bag _ cs = ∑ i ∈ selected,
      (classEdges (T := BoundaryPairKind r) (real.filter (fun e => colour e = i)) i).val)
    (intact : ∀ c ∈ retained \ lost, ∀ a b : BoundaryPairKind r, a ≠ b →
      ∀ i : Fin cs.length, (.inr (a, c) : AuxEdge E (BoundaryPairKind r) q) ∈ (cs.get i).edges →
      ∀ j : Fin q, (.inr (b, j) : AuxEdge E (BoundaryPairKind r) q) ∉ (cs.get i).edges)
    (bound : ℕ) (degree : ∀ v, ((real.filter (fun e => colour e ∈ selected)).filter
      (G.Incides v)).card ≤ bound)
    (hall : 16 * bound + lost.card ≤ retained.card) (room : 10 * bound < selected.card)
    (target : (L → Bool) → ℕ)
    (types : ∀ s, (splitTypes pin s).card % 2 = target s % 2)
    (good : ∀ x ∉ selected, ∀ s,
      ((G.onEdges (real.filter (fun e => colour e = x))).cutEdges
        (univ.filter (fun v => s (label v) = true))).card % 2 = target s % 2) :
    ∃ C : G.ColouringOn real q,
      (∀ e : real, C.colour e ∈ selected ↔ colour e ∈ selected) ∧
      (∀ e : real, colour e ∉ selected → C.colour e = colour e) ∧
      ∀ x s, ((G.onEdges (real.filter (fun e => ∃ he : e ∈ real, C.colour ⟨e, he⟩ = x))).cutEdges
        (univ.filter (fun v => s (label v) = true))).card % 2 = target s % 2 := by
  classical
  let A := G.boundaryCircuitSystem label
  let B := system A pin q
  let R := real.filter (fun e => colour e ∈ selected)
  let Emb : E ↪ AuxEdge E (BoundaryPairKind r) q := Function.Embedding.inl
  let ink := R.map Emb
  let instanceIndex : DecidableEq (Fin cs.length) := Classical.decEq _
  have hrows : FiveInventory.bag B cs = ∑ i ∈ selected,
      (classEdges (T := BoundaryPairKind r) (realClass real colour i) i).val := hcs
  obtain ⟨unique, physical, typeCopies, ordinary, belongs⟩ := final_owners A pin real colour selected cs hrows
  have cover (e) (he : e ∈ ink) : ∃ i, e ∈ (cs.get i).edges := by
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    exact ((physical f).mp (mem_filter.mp hf)).exists
  have cap (p : Port L (AuxPort V (BoundaryPairKind r))) :
      (ink.filter (Hits B p)).card ≤ bound := by
    rcases p with ⟨l, v | v⟩
    · have sub : ink.filter (Hits B (l, Sum.inl v)) ⊆ (R.filter (G.Incides v)).map Emb := by
        intro e he
        obtain ⟨hf, hp⟩ := mem_filter.mp he
        change e ∈ R.map Emb at hf
        obtain ⟨f, hR, hfe⟩ := (Finset.mem_map (f := Emb) (s := R)).mp hf
        subst e
        have hit : Hits A (l, v) f := by
          simpa [B, Emb, system, Hits, place, Prod.ext_iff] using hp
        exact mem_map.mpr ⟨f, mem_filter.mpr ⟨hR, G.boundaryCircuit_hits_incides label (l, v) f hit⟩, rfl⟩
      simpa only [card_map] using (card_le_card sub).trans
        (show ((R.filter (G.Incides v)).map Emb).card ≤ bound by simpa only [card_map] using degree v)
    · have hempty : ink.filter (Hits B (l, Sum.inr v)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hf, hp⟩ := mem_filter.mp he
        obtain ⟨f, _, rfl⟩ := mem_map.mp hf
        simp [Emb, B, system, Hits, place] at hp
      simp [hempty]
  have count (t : BoundaryPairKind r) : (typeSet A pin cs.get t).card = Fintype.card selected := by
    obtain ⟨equiv, _⟩ := bank_bijection A pin cs.get selected t (typeCopies t) (fun i c => belongs i t c)
    simpa only [Fintype.card_coe] using (Fintype.card_congr equiv).symm
  have long (a b : BoundaryPairKind r) (ne : a ≠ b) :
      16 * bound ≤ (typeSet A pin cs.get a \ typeSet A pin cs.get b).card := by
    have h : retained.card ≤ (typeSet A pin cs.get a \ typeSet A pin cs.get b).card + lost.card :=
      intact_count A pin cs.get (removed := lost) hretained
        (typeCopies a) (fun i c => belongs i a c) (fun c hc => intact c hc a b ne)
    omega
  have extra (i : Fin cs.length) (t : BoundaryPairKind r) (hi : i ∈ typeSet A pin cs.get t) :
      ∃ e ∈ (cs.get i).edges, e ∉ ink := by
    have hi' : ∃ c : Fin q, (.inr (t, c) : AuxEdge E (BoundaryPairKind r) q) ∈ (cs.get i).edges := by
      simpa only [typeSet, Finset.mem_filter, mem_univ, true_and] using hi
    obtain ⟨c, hc⟩ := hi'
    exact ⟨.inr (t, c), hc, by simp [ink, Emb]⟩
  have hpaint : ∃ (paint : Fin cs.length → selected) (edgeColour : ink → selected),
      Realizes B ink cs.get paint edgeColour ∧
      ∀ t : BoundaryPairKind r, Function.Bijective (fun i : typeSet A pin cs.get t => paint i.val) := by
    have hroom : 10 * bound < Fintype.card selected := by simpa only [Fintype.card_coe] using room
    rcases r with _ | (_ | _)
    · obtain ⟨paint, col, works⟩ := paint_zero B ink cs.get cover unique hsmall bound cap hroom
      exact ⟨paint, col, works, fun t => nomatch t⟩
    · obtain ⟨paint, col, works, once⟩ :=
        paint_one B ink cs.get _ (count ()) cover unique hsmall bound cap hroom
      exact ⟨paint, col, works, fun t => by cases t; exact once⟩
    · obtain ⟨paint, col, works, left, right⟩ :=
        paint_marked_two (typeSet A pin cs.get false) (typeSet A pin cs.get true)
          B ink cs.get cover unique hsmall
          (fun i hi => (mem_union.mp hi).elim (extra i false) (extra i true))
          bound cap (count false) (count true) (long false true Bool.false_ne_true) hroom
      exact ⟨paint, col, works, fun t => by cases t; exact left; exact right⟩
  obtain ⟨paint, edgeColour, works, paintedTypes⟩ := hpaint
  let incl (e : E) (he : e ∈ real) (hx : colour e ∈ selected) : ink :=
    ⟨Emb e, mem_map.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩, rfl⟩⟩
  let final (e : real) : Fin q := if hx : colour e.val ∈ selected
    then (edgeColour (incl e.val e.property hx)).val else colour e
  have hfinal (e : real) : final e ∈ selected ↔ colour e.val ∈ selected := by
    by_cases hx : colour e.val ∈ selected
    · simp only [final, dif_pos hx]
      exact iff_of_true (edgeColour _).property hx
    · simp only [final, dif_neg hx]
  have hfixed (e : real) (hx : colour e.val ∉ selected) : final e = colour e := dif_neg hx
  let C : G.ColouringOn real q := ⟨final, by
    intro e f ne adjacent same
    by_cases hx : colour e.val ∈ selected
    · have hy := (hfinal f).mp (same ▸ (hfinal e).mpr hx)
      have same' : edgeColour (incl e e.property hx) = edgeColour (incl f f.property hy) :=
        Subtype.ext (by simpa only [final, dif_pos hx, dif_pos hy] using same)
      obtain ⟨v, he, hf⟩ := adjacent
      have carry {e : E} (h : G.Incides v e) : Hits B (label v, Sum.inl v) (Emb e) := by
        have k := (G.boundaryCircuit_hits label v e).mpr h
        simpa [A, B, Emb, system, Hits, place, Prod.ext_iff] using k
      have eq := works.2 (incl e e.property hx) (incl f f.property hy) _ (carry he) (carry hf) same'
      exact ne (Subtype.ext (Sum.inl.inj (congrArg Subtype.val eq)))
    · have hy : colour f.val ∉ selected := fun h => hx ((hfinal e).mp (same.symm ▸ (hfinal f).mpr h))
      exact proper (fun h => ne (Subtype.ext h)) adjacent ((hfixed e hx).symm.trans (same.trans (hfixed f hy)))⟩
  refine ⟨C, hfinal, hfixed, ?_⟩
  intro x s
  rw [← G.boundaryCircuit_cut_card label]
  by_cases hx : x ∈ selected
  · let col : selected := ⟨x, hx⟩
    have row : real.filter (fun e => ∃ he : e ∈ real, C.colour ⟨e, he⟩ = x) =
        colorRow A pin cs.get R paint col := by
      unfold colorRow
      ext e
      constructor
      · intro he
        obtain ⟨_, hmem, same⟩ := mem_filter.mp he
        have hs : colour e ∈ selected := (hfinal ⟨e, hmem⟩).mp (show C.colour ⟨e, hmem⟩ ∈ selected by rw [same]; exact hx)
        have hR : e ∈ R := mem_filter.mpr ⟨hmem, hs⟩
        have hc := ((physical e).mp ⟨hmem, hs⟩).exists
        obtain ⟨i, hi⟩ := hc
        have eq := works.1 i (incl e hmem hs) hi
        have hx' : edgeColour (incl e hmem hs) = col := Subtype.ext (by
          simpa only [C, final, dif_pos hs] using same)
        simp only [Finset.mem_filter]
        exact ⟨hR, i, eq.symm.trans hx', hi⟩
      · intro he
        simp only [Finset.mem_filter] at he
        obtain ⟨hR, i, hi, hit⟩ := he
        obtain ⟨hmem, hs⟩ := mem_filter.mp hR
        have eq := (works.1 i (incl e hmem hs) hit).trans hi
        exact mem_filter.mpr ⟨hmem, hmem, by
          simpa only [C, final, dif_pos hs] using congrArg Subtype.val eq⟩
    rw [row]
    exact (assigned_parity A pin cs.get R paint unique
      (fun i e h => mem_filter.mpr (ordinary i e h)) paintedTypes col s).trans (types s)
  · have row : real.filter (fun e => ∃ he : e ∈ real, C.colour ⟨e, he⟩ = x) =
        real.filter (fun e => colour e = x) := by
      ext e
      constructor
      · intro he
        obtain ⟨_, hm, hc⟩ := mem_filter.mp he
        have hs : colour e ∉ selected := fun h => hx (hc ▸ (hfinal ⟨e, hm⟩).mpr h)
        exact mem_filter.mpr ⟨hm, (hfixed ⟨e, hm⟩ hs).symm.trans hc⟩
      · intro he
        obtain ⟨hm, hc⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hm, hm, (hfixed ⟨e, hm⟩ (hc.symm ▸ hx)).trans hc⟩
    rw [row, G.boundaryCircuit_cut_card label]
    exact good x hx s

#audit_mathlib_axioms boundaryAuxiliary_recolour

end Stiebitz.Multigraph
