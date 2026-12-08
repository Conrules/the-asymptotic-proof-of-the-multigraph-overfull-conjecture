import StiebitzOverfull.BoundaryMatching
import StiebitzOverfull.Palette

namespace Stiebitz.Multigraph

open Finset

variable {V E : Type} [DecidableEq V] (G : Multigraph V E)

/-- The endpoint opposite the specified centre on an incident edge. -/
def oppositeEndpoint (u : V) (e : E) : V :=
  if G.tail e = u then G.head e else G.tail e

theorem incides_iff_centre_or_opposite {u : V} {e : E} (he : G.Incides u e) (v : V) :
    G.Incides v e ↔ v = u ∨ v = G.oppositeEndpoint u e := by
  rcases he with ht | hh
  · simp [Incides, oppositeEndpoint, ht, eq_comm]
  · by_cases ht : G.tail e = u
    · simp [Incides, oppositeEndpoint, ht, hh, eq_comm]
    · simp [Incides, oppositeEndpoint, ht, hh, eq_comm, or_comm]

variable [Fintype E] [DecidableEq E] [Fintype V]

omit [DecidableEq E] in
private theorem opposite_fibre_card_le {A : Finset E} {u : V} (hstar : ∀ e ∈ A, G.Incides u e)
    {μ : ℕ} (hμ : G.maxMultiplicity ≤ μ) (v : V) :
    (univ.filter (fun e : ↥A => G.oppositeEndpoint u e = v)).card ≤ μ := by
  classical
  let Q := univ.filter (fun e : ↥A => G.oppositeEndpoint u e = v)
  have hsub : Q.map (Function.Embedding.subtype (fun e => e ∈ A)) ⊆ G.edgesBetween u v := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    have hOpp := (mem_filter.mp hf).2
    rcases hstar f f.property with ht | hh
    · have hhead : G.head f = v := by simpa [oppositeEndpoint, ht] using hOpp
      exact G.mem_edgesBetween.mpr (Or.inl ⟨ht, hhead⟩)
    · have ht : G.tail f ≠ u := fun h => G.loopless f (h.trans hh.symm)
      have htail : G.tail f = v := by simpa [oppositeEndpoint, ht] using hOpp
      exact G.mem_edgesBetween.mpr (Or.inr ⟨htail, hh⟩)
  have hc := card_le_card hsub
  rw [card_map] at hc
  exact hc.trans ((G.multiplicity_le_maxMultiplicity u v).trans hμ)

omit [DecidableEq E] in
theorem opposite_in_set_card_le {A : Finset E} {u : V} (star : ∀ e ∈ A, G.Incides u e)
    {μ : ℕ} (hμ : G.maxMultiplicity ≤ μ) (s : Finset V) :
    (univ.filter (fun e : ↥A => G.oppositeEndpoint u e ∈ s)).card ≤ s.card * μ := by
  classical
  have heq : univ.filter (fun e : ↥A => G.oppositeEndpoint u e ∈ s) =
      s.biUnion (fun v => univ.filter (fun e : ↥A => G.oppositeEndpoint u e = v)) := by
    ext e
    simp
  rw [heq]
  exact card_biUnion_le_card_mul s _ μ (fun v _ => G.opposite_fibre_card_le star hμ v)

omit [Fintype V] [Fintype E] in
/-- Restore one whole private connection by assigning its colours to the
original slots through a dense available-palette matching. -/
theorem ColouringOn.extend_star_hall {A S : Finset E} (C : G.ColouringOn A q) (u : V)
    (star : ∀ e ∈ S, G.Incides u e) (P : Finset (Fin q)) (hcard : S.card = P.card)
    (hdis : Disjoint A S) (hcentre : Disjoint (C.coloursAt u) P)
    (hleft : ∀ e : ↥S,
      2 * (univ.filter (fun i : ↥P => (i : Fin q) ∈ C.coloursAt (G.oppositeEndpoint u e))).card < P.card)
    (hright : ∀ i : ↥P,
      2 * (univ.filter (fun e : ↥S => (i : Fin q) ∈ C.coloursAt (G.oppositeEndpoint u e))).card < P.card) :
    ∃ D : G.ColouringOn S q, D.coloursAt u = P ∧
      ∃ hpal : ∀ v, Disjoint (C.coloursAt v) (D.coloursAt v),
        ∀ e : ↥A, (C.merge D hdis hpal).colour ⟨e, mem_union_left _ e.property⟩ = C.colour e := by
  classical
  let forbidden (e : ↥S) (i : ↥P) := (i : Fin q) ∈ C.coloursAt (G.oppositeEndpoint u e)
  have hcard' : Fintype.card ↥S = Fintype.card ↥P := by simpa using hcard
  have hL (e : ↥S) : Fintype.card ↥P < 2 * ((univ : Finset ↥P).filter (fun i => ¬ forbidden e i)).card := by
    have hs := card_filter_add_card_filter_not (s := (univ : Finset ↥P)) (p := forbidden e)
    have hh := hleft e
    rw [card_univ, Fintype.card_coe] at hs
    rw [Fintype.card_coe]
    change 2 * ((univ : Finset ↥P).filter (forbidden e)).card < P.card at hh
    omega
  have hR (i : ↥P) : Fintype.card ↥S < 2 * ((univ : Finset ↥S).filter (fun e => ¬ forbidden e i)).card := by
    have hs := card_filter_add_card_filter_not (s := (univ : Finset ↥S)) (p := fun e => forbidden e i)
    have hh := hright i
    rw [card_univ, Fintype.card_coe] at hs
    rw [Fintype.card_coe]
    change 2 * ((univ : Finset ↥S).filter (fun e => forbidden e i)).card < P.card at hh
    omega
  obtain ⟨f, hf⟩ := Stiebitz.exists_dense_matching (fun e i => ¬ forbidden e i) hcard' hL hR
  let D : G.ColouringOn S q := ⟨fun e => (f e).val,
    fun {e t} hne _ h => hne (f.injective (Subtype.ext h))⟩
  have hp : D.coloursAt u = P := by
    ext i
    constructor
    · intro hi
      obtain ⟨e, _, he⟩ := D.mem_coloursAt.mp hi
      exact he ▸ (f e).property
    · intro hi
      obtain ⟨e, he⟩ := f.surjective ⟨i, hi⟩
      exact D.mem_coloursAt.mpr ⟨e, star _ e.property, congrArg Subtype.val he⟩
  have hpal (v : V) : Disjoint (C.coloursAt v) (D.coloursAt v) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨e, he, rfl⟩ := D.mem_coloursAt.mp hj
    rcases (G.incides_iff_centre_or_opposite (star _ e.property) v).mp he with rfl | rfl
    · exact disjoint_left.mp hcentre hi (f e).property
    · exact hf e hi
  exact ⟨D, hp, hpal, fun e => C.merge_colour_left D hdis hpal e⟩

end Stiebitz.Multigraph
