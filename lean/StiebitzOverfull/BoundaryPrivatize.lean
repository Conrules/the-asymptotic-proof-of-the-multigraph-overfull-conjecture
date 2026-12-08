import StiebitzOverfull.BoundaryCutIdentity
import Mathlib.Data.Fintype.Sum

namespace Stiebitz.Multigraph

open Finset

variable {V E : Type} (G : Multigraph V E)

/-- Replace the selected endpoint of each edge by a distinct private leaf.
`some false` replaces the tail, `some true` the head, and `none` neither. -/
def privatizeEnds (side : E → Option Bool) : Multigraph (V ⊕ E) E where
  tail e := if side e = some false then .inr e else .inl (G.tail e)
  head e := if side e = some true then .inr e else .inl (G.head e)
  loopless e := by
    rcases hs : side e with _ | b
    · simpa [hs] using G.loopless e
    · cases b <;> simp

/-- Give each used private endpoint the label of the endpoint it replaces. -/
def privatizedLabels {L : Type} (side : E → Option Bool) (labels : V → Option L) :
    V ⊕ E → Option L
  | .inl v => labels v
  | .inr e => (side e).elim none (fun head => if head then labels (G.head e) else labels (G.tail e))

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

noncomputable def privatizedShore (side : E → Option Bool) (S : Finset V) : Finset (V ⊕ E) := by
  classical exact univ.filter fun v => match v with
    | .inl v => v ∈ S
    | .inr e => (side e).elim False (fun head => if head then G.head e ∈ S else G.tail e ∈ S)

omit [DecidableEq V] [DecidableEq E] in
@[simp] theorem mem_privatizedShore_old {side : E → Option Bool} {S : Finset V} {v : V} :
    Sum.inl v ∈ G.privatizedShore side S ↔ v ∈ S := by simp [privatizedShore]

omit [DecidableEq V] [DecidableEq E] in
private theorem mem_privatized_tail {side : E → Option Bool} {S : Finset V} {e : E} :
    (G.privatizeEnds side).tail e ∈ G.privatizedShore side S ↔ G.tail e ∈ S := by
  rcases hs : side e with _ | b
  · simp [privatizeEnds, hs]
  · cases b <;> simp [privatizeEnds, privatizedShore, hs]

omit [DecidableEq V] [DecidableEq E] in
private theorem mem_privatized_head {side : E → Option Bool} {S : Finset V} {e : E} :
    (G.privatizeEnds side).head e ∈ G.privatizedShore side S ↔ G.head e ∈ S := by
  rcases hs : side e with _ | b
  · simp [privatizeEnds, hs]
  · cases b <;> simp [privatizeEnds, privatizedShore, hs]

/-- Privatization preserves the individual copies of every label cut. -/
theorem privatized_cut_edges (side : E → Option Bool) (S : Finset V) :
    (G.privatizeEnds side).cutEdges (G.privatizedShore side S) = G.cutEdges S := by
  ext e
  simp only [mem_cutEdges, G.mem_privatized_tail, G.mem_privatized_head]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem old_incidence_of_privatized {side : E → Option Bool} {e : E} {v : V} :
    (G.privatizeEnds side).Incides (.inl v) e → G.Incides v e := by
  rcases hs : side e with _ | b
  · simp [Incides, privatizeEnds, hs]
  · cases b <;> simp [Incides, privatizeEnds, hs] <;> tauto

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem private_incidence_of_privatized {side : E → Option Bool} {e f : E} :
    (G.privatizeEnds side).Incides (.inr f) e → e = f := by
  rcases hs : side e with _ | b
  · simp [Incides, privatizeEnds, hs]
  · cases b <;> simp [Incides, privatizeEnds, hs]

theorem privatized_old_cutDegree_le (side : E → Option Bool) (S : Finset V) (v : V) :
    (G.privatizeEnds side).cutDegree (G.privatizedShore side S) (.inl v) ≤ G.cutDegree S v := by
  unfold cutDegree
  rw [G.privatized_cut_edges]
  apply card_le_card
  intro e he
  obtain ⟨hc, hv⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hc, G.old_incidence_of_privatized hv⟩

omit [Fintype V] in
theorem privatized_private_degree_le_one (side : E → Option Bool) (e : E) :
    (G.privatizeEnds side).degree (.inr e) ≤ 1 := by
  apply card_le_one.mpr
  intro f hf g hg
  exact ((G.private_incidence_of_privatized ((G.privatizeEnds side).mem_incidentEdges.mp hf))).trans
    (G.private_incidence_of_privatized ((G.privatizeEnds side).mem_incidentEdges.mp hg)).symm

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- The original edge colours remain proper after replacing endpoints by
private leaves, because this introduces no new edge adjacency. -/
theorem ProperColoring.privatize_ends {q : ℕ} {colour : E → Fin q}
    (hc : G.ProperColoring colour) (side : E → Option Bool) :
    (G.privatizeEnds side).ProperColoring colour := by
  intro e f hne hadj
  obtain ⟨v, he, hf⟩ := hadj
  cases v with
  | inl u => exact hc hne ⟨u, G.old_incidence_of_privatized he, G.old_incidence_of_privatized hf⟩
  | inr u => exact (hne ((G.private_incidence_of_privatized he).trans
      (G.private_incidence_of_privatized hf).symm)).elim

/-- The even-shore endpoint inequalities survive endpoint privatization.
Old degrees can only decrease, and each new endpoint has degree at most one. -/
theorem privatized_even_endpoint_inequality (side : E → Option Bool) (S : Finset V)
    (heven : Even (G.cutEdges S).card) (hcut : ∀ v, 2 * G.cutDegree S v ≤ (G.cutEdges S).card)
    (w : V ⊕ E) :
    2 * (G.privatizeEnds side).cutDegree (G.privatizedShore side S) w ≤
      ((G.privatizeEnds side).cutEdges (G.privatizedShore side S)).card := by
  cases w with
  | inl v =>
    rw [G.privatized_cut_edges]
    exact (Nat.mul_le_mul_left 2 (G.privatized_old_cutDegree_le side S v)).trans (hcut v)
  | inr e =>
    apply (G.privatizeEnds side).twice_cutDegree_le_of_degree_one _ _ (G.privatized_private_degree_le_one side e)
    simpa only [G.privatized_cut_edges] using heven

end Stiebitz.Multigraph
