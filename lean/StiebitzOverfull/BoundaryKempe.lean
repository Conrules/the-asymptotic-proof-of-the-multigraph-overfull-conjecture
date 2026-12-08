import StiebitzOverfull.BoundaryParitySwitch
import StiebitzOverfull.Palette

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} (G : Multigraph V E) {q : ℕ}

def TwoColours (_G : Multigraph V E) (colour : E → Fin q) (a b : Fin q) (e : E) : Prop :=
  colour e = a ∨ colour e = b

instance (colour : E → Fin q) (a b : Fin q) (e : E) : Decidable (G.TwoColours colour a b e) :=
  inferInstanceAs (Decidable (colour e = a ∨ colour e = b))

/-- The edge-copy graph governing the two-colour components. Its vertices
are copies of multigraph edges, so parallel edges remain distinct. -/
def twoColourCopyGraph (colour : E → Fin q) (a b : Fin q) : SimpleGraph E where
  Adj e f := e ≠ f ∧ G.TwoColours colour a b e ∧ G.TwoColours colour a b f ∧ G.AdjacentEdges e f
  symm := by
    constructor
    intro e f h
    exact ⟨h.1.symm, h.2.2.1, h.2.1, G.adjacentEdges_comm.mp h.2.2.2⟩
  loopless := by constructor; intro e h; exact h.1 rfl

variable [DecidableEq E]

/-- Swap colours `a,b` on the selected edge copies. -/
def kempeRecolour (_G : Multigraph V E) (colour : E → Fin q) (a b : Fin q) (s : Finset E) (e : E) : Fin q :=
  if e ∈ s then Equiv.swap a b (colour e) else colour e

private theorem swap_has_twoColours {a b k : Fin q} (h : k = a ∨ k = b) :
    Equiv.swap a b k = a ∨ Equiv.swap a b k = b := by
  rcases h with rfl | rfl <;> simp

/-- The closure condition is exact: no selected edge has a two-colour
neighbor outside the set. Swapping the set maintains a proper colouring. -/
theorem kempeRecolour_proper {colour : E → Fin q} (hc : G.ProperColoring colour)
    (a b : Fin q) (s : Finset E) (hmono : ∀ e ∈ s, G.TwoColours colour a b e)
    (hclosed : ∀ e ∈ s, ∀ f, G.AdjacentEdges e f → G.TwoColours colour a b f → f ∈ s) :
    G.ProperColoring (G.kempeRecolour colour a b s) := by
  intro e f hne hadj hco
  by_cases he : e ∈ s <;> by_cases hf : f ∈ s
  · apply hc hne hadj
    apply (Equiv.swap a b).injective
    simpa [kempeRecolour, he, hf] using hco
  · have hh : Equiv.swap a b (colour e) = colour f := by simpa [kempeRecolour, he, hf] using hco
    have htwo : G.TwoColours colour a b f := by
      unfold TwoColours
      rw [← hh]
      exact swap_has_twoColours (hmono e he)
    exact hf (hclosed e he f hadj htwo)
  · have hh : Equiv.swap a b (colour f) = colour e := by simpa [kempeRecolour, he, hf] using hco.symm
    have htwo : G.TwoColours colour a b e := by
      unfold TwoColours
      rw [← hh]
      exact swap_has_twoColours (hmono f hf)
    exact he (hclosed f hf e (G.adjacentEdges_comm.mp hadj) htwo)
  · exact hc hne hadj (by simpa [kempeRecolour, he, hf] using hco)

theorem kempeRecolour_other_colour {colour : E → Fin q} {a b k : Fin q} (ha : k ≠ a) (hb : k ≠ b)
    (s : Finset E) (e : E) : G.kempeRecolour colour a b s e = k ↔ colour e = k := by
  by_cases he : e ∈ s
  · rw [kempeRecolour, if_pos he]
    have hp : Equiv.swap a b k = k := Equiv.swap_apply_of_ne_of_ne ha hb
    exact ⟨fun h => (Equiv.swap a b).injective (h.trans hp.symm), fun h => h ▸ hp⟩
  · rw [kempeRecolour, if_neg he]

variable [Fintype E]

noncomputable def kempeComponent (colour : E → Fin q) (a b : Fin q) (seed : E) : Finset E := by
  classical exact univ.filter (fun e => (G.twoColourCopyGraph colour a b).Reachable seed e)

omit [DecidableEq E] in
theorem mem_kempeComponent {colour : E → Fin q} {a b : Fin q} {seed e : E} :
    e ∈ G.kempeComponent colour a b seed ↔ (G.twoColourCopyGraph colour a b).Reachable seed e := by
  classical simp [kempeComponent]

omit [DecidableEq E] in
theorem kempeComponent_twoColours {colour : E → Fin q} {a b : Fin q} {seed : E}
    (hseed : G.TwoColours colour a b seed) :
    ∀ e ∈ G.kempeComponent colour a b seed, G.TwoColours colour a b e := by
  have along {u v : E} (p : (G.twoColourCopyGraph colour a b).Walk u v) :
      G.TwoColours colour a b u → G.TwoColours colour a b v := by
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun _ => ih hab.2.2.1
  intro e he
  obtain ⟨p⟩ := G.mem_kempeComponent.mp he
  exact along p hseed

theorem kempeComponent_swap_proper {colour : E → Fin q} (hc : G.ProperColoring colour)
    (a b : Fin q) (seed : E) (hseed : G.TwoColours colour a b seed) :
    G.ProperColoring (G.kempeRecolour colour a b (G.kempeComponent colour a b seed)) := by
  apply G.kempeRecolour_proper hc a b _ (G.kempeComponent_twoColours hseed)
  intro e he f hadj htwo
  by_cases h : e = f
  · simpa [h] using he
  · have hp := G.mem_kempeComponent.mp he
    have hA : (G.twoColourCopyGraph colour a b).Adj e f :=
      ⟨h, G.kempeComponent_twoColours hseed e he, htwo, hadj⟩
    exact G.mem_kempeComponent.mpr (hp.trans hA.reachable)

variable [DecidableEq V]

/-- The bit for whether a colour is represented at a vertex. -/
def ColourCovered (colour : E → Fin q) (v : V) (i : Fin q) : Prop :=
  ∃ e, G.Incides v e ∧ colour e = i

noncomputable def coverBit (colour : E → Fin q) (v : V) (i : Fin q) : ZMod 2 :=
  @ite (ZMod 2) (G.ColourCovered colour v i) (Classical.propDecidable _) 1 0

private theorem one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

omit [DecidableEq E] in
theorem coverBit_eq_sum {colour : E → Fin q} (hc : G.ProperColoring colour) (v : V) (i : Fin q) :
    G.coverBit colour v i = ∑ e ∈ G.incidentEdges v, (if colour e = i then 1 else 0 : ZMod 2) := by
  classical
  let Q := (G.incidentEdges v).filter (fun e => colour e = i)
  have hle : Q.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    by_contra hne
    have he' := mem_filter.mp he
    have hf' := mem_filter.mp hf
    exact hc hne ⟨v, G.mem_incidentEdges.mp he'.1, G.mem_incidentEdges.mp hf'.1⟩
      (he'.2.trans hf'.2.symm)
  have he : Q.Nonempty ↔ G.ColourCovered colour v i := by simp [Q, ColourCovered, Finset.Nonempty]
  rw [← sum_filter]
  change G.coverBit colour v i = ∑ _e ∈ Q, (1 : ZMod 2)
  rw [sum_const, nsmul_one]
  by_cases h : Q.Nonempty
  · have hpos := card_pos.mpr h
    have hcard : Q.card = 1 := by omega
    simp [coverBit, he.mp h, hcard]
  · have hzero := not_nonempty_iff_eq_empty.mp h
    have hcov : ¬G.ColourCovered colour v i := fun p => h (he.mpr p)
    simp [coverBit, hcov, hzero]

omit [Fintype E] [DecidableEq V] in
theorem covered_kempe_other_colour (colour : E → Fin q) {a b i : Fin q} (ha : i ≠ a) (hb : i ≠ b)
    (s : Finset E) (v : V) : G.ColourCovered (G.kempeRecolour colour a b s) v i ↔ G.ColourCovered colour v i := by
  simp only [ColourCovered, G.kempeRecolour_other_colour ha hb]

/-- Both switched colours gain or lose coverage, modulo two, exactly at
the vertices of odd degree in the switched component. -/
theorem kempe_coverBit_change {colour : E → Fin q} (hc : G.ProperColoring colour)
    {a b i : Fin q} (hab : a ≠ b) (hi : i = a ∨ i = b) (s : Finset E)
    (hmono : ∀ e ∈ s, G.TwoColours colour a b e)
    (hclosed : ∀ e ∈ s, ∀ f, G.AdjacentEdges e f → G.TwoColours colour a b f → f ∈ s) (v : V) :
    G.coverBit (G.kempeRecolour colour a b s) v i + G.coverBit colour v i =
      ((s.filter (G.Incides v)).card : ZMod 2) := by
  have hp := G.kempeRecolour_proper hc a b s hmono hclosed
  rw [G.coverBit_eq_sum hp, G.coverBit_eq_sum hc, ← sum_add_distrib]
  have hs : s.filter (G.Incides v) = (G.incidentEdges v).filter (fun e => e ∈ s) := by
    ext e
    simp [and_comm]
  rw [hs, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∈ s
  · have ht := hmono e he
    unfold TwoColours at ht
    rcases ht with ht | ht <;> rcases hi with rfl | rfl <;>
      simp [kempeRecolour, he, ht, hab, hab.symm]
  · by_cases h : colour e = i <;> simp [kempeRecolour, he, h, one_add_one]

variable [Fintype V]

/-- The change in a label's coverage parity is the cut parity of the
switched edge set. This tests both colours at once and handles parallel
copies, including two-edge circuits. -/
theorem kempe_label_parity_change {colour : E → Fin q} (hc : G.ProperColoring colour)
    {a b i : Fin q} (hab : a ≠ b) (hi : i = a ∨ i = b) (s : Finset E)
    (hmono : ∀ e ∈ s, G.TwoColours colour a b e)
    (hclosed : ∀ e ∈ s, ∀ f, G.AdjacentEdges e f → G.TwoColours colour a b f → f ∈ s) (T : Finset V) :
    (∑ v ∈ T, G.coverBit (G.kempeRecolour colour a b s) v i) +
      (∑ v ∈ T, G.coverBit colour v i) = (((G.onEdges s).cutEdges T).card : ZMod 2) := by
  classical
  rw [← sum_add_distrib]
  simp_rw [G.kempe_coverBit_change hc hab hi s hmono hclosed]
  have hcount (v : V) : (s.filter (G.Incides v)).card = (G.onEdges s).degree v := by
    rw [G.onEdges_degree]
    congr 1
    ext e
    simp [and_comm]
  simp_rw [hcount]
  rw [← Nat.cast_sum, (G.onEdges s).sum_degree_eq_twice_inside_add_cut]
  push_cast
  simp [show (2 : ZMod 2) = 0 by decide]

end Stiebitz.Multigraph
