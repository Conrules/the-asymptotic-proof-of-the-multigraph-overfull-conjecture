import StiebitzOverfull.PaletteInterfaces

/-!
# Exact palettes on an ambient set of edge copies

The local vertex type of a block can be a subtype or a disjoint sum. An exact
embedding of its edge copies transfers the local colouring without changing
the colours incident with any embedded vertex.
-/

namespace Stiebitz.Multigraph

open Finset

variable {V E W F : Type} {G : Multigraph V E} {H : Multigraph W F}

/-- A local graph has an injective vertex map and uses exactly the selected
ambient edge copies. -/
structure ExactInclusion (H : Multigraph W F) (G : Multigraph V E) (S : Finset E) where
  vertex : W ↪ V
  edge : F ≃ ↥S
  tail_eq (e : F) : G.tail (edge e) = vertex (H.tail e)
  head_eq (e : F) : G.head (edge e) = vertex (H.head e)

namespace ExactInclusion

variable {S : Finset E} (M : ExactInclusion H G S)

theorem incides_iff (u : W) (e : F) : G.Incides (M.vertex u) ((M.edge e).val) ↔ H.Incides u e := by
  unfold Incides
  rw [M.tail_eq e, M.head_eq e]
  simp only [M.vertex.injective.eq_iff]

theorem vertex_exists_of_incides {v : V} {e : F} (h : G.Incides v ((M.edge e).val)) :
    ∃ u : W, M.vertex u = v := by
  rcases h with h | h
  · exact ⟨H.tail e, (M.tail_eq e).symm.trans h⟩
  · exact ⟨H.head e, (M.head_eq e).symm.trans h⟩

theorem adjacent_iff (e f : F) : G.AdjacentEdges ((M.edge e).val) ((M.edge f).val) ↔ H.AdjacentEdges e f := by
  constructor
  · rintro ⟨v, he, hf⟩
    obtain ⟨u, rfl⟩ := M.vertex_exists_of_incides he
    exact ⟨u, (M.incides_iff _ _).mp he, (M.incides_iff _ _).mp hf⟩
  · rintro ⟨u, he, hf⟩
    exact ⟨M.vertex u, (M.incides_iff _ _).mpr he, (M.incides_iff _ _).mpr hf⟩

variable [Fintype F]

/-- A full colouring of the local graph becomes a partial ambient colouring. -/
def transfer {q : ℕ} (C : H.ColouringOn Finset.univ q) : G.ColouringOn S q where
  colour e := C.colour ⟨M.edge.symm e, Finset.mem_univ _⟩
  proper := by
    intro e f hne hadj
    apply C.proper
    · exact fun h => hne (M.edge.symm.injective (congrArg Subtype.val h))
    · have he := (M.edge.apply_symm_apply e)
      have hf := (M.edge.apply_symm_apply f)
      apply (M.adjacent_iff (M.edge.symm e) (M.edge.symm f)).mp
      change G.AdjacentEdges e.val f.val at hadj
      simpa only [he, hf] using hadj

variable [DecidableEq V] [DecidableEq W]

theorem transfer_mem_coloursAt {q : ℕ} (C : H.ColouringOn Finset.univ q) (v : V) (i : Fin q) :
    i ∈ (M.transfer C).coloursAt v ↔ ∃ u : W, M.vertex u = v ∧ i ∈ C.coloursAt u := by
  constructor
  · intro hi
    obtain ⟨e, he, hcol⟩ := (ColouringOn.mem_coloursAt).mp hi
    have he' : G.Incides v ((M.edge (M.edge.symm e)).val) := by simpa only [Equiv.apply_symm_apply] using he
    obtain ⟨u, rfl⟩ := M.vertex_exists_of_incides he'
    exact ⟨u, rfl, (ColouringOn.mem_coloursAt).mpr
      ⟨⟨M.edge.symm e, Finset.mem_univ _⟩, (M.incides_iff _ _).mp he', hcol⟩⟩
  · rintro ⟨u, rfl, hi⟩
    obtain ⟨e, he, hc⟩ := (ColouringOn.mem_coloursAt).mp hi
    apply (ColouringOn.mem_coloursAt).mpr
    refine ⟨M.edge e.val, (M.incides_iff _ _).mpr he, ?_⟩
    unfold transfer
    change C.colour ⟨M.edge.symm (M.edge e.val), _⟩ = i
    simpa only [Equiv.symm_apply_apply] using hc

theorem transfer_coloursAt {q : ℕ} (C : H.ColouringOn Finset.univ q) (u : W) :
    (M.transfer C).coloursAt (M.vertex u) = C.coloursAt u := by
  ext i
  rw [M.transfer_mem_coloursAt]
  constructor
  · rintro ⟨v, hv, hi⟩
    exact M.vertex.injective hv ▸ hi
  · intro hi
    exact ⟨u, rfl, hi⟩

/-- The degree of a transferred block is precisely the number of its copies
incident with the image vertex. -/
theorem degree_eq (u : W) : H.degree u = (G.onEdges S).degree (M.vertex u) := by
  unfold degree
  let eqv : ↥(H.incidentEdges u) ≃ ↥((G.onEdges S).incidentEdges (M.vertex u)) := {
    toFun e := ⟨M.edge e.val, (G.onEdges S).mem_incidentEdges.mpr
      ((M.incides_iff _ _).mpr (H.mem_incidentEdges.mp e.property))⟩
    invFun e := ⟨M.edge.symm e.val, H.mem_incidentEdges.mpr ((M.incides_iff _ _).mp (by
      have h := (G.onEdges S).mem_incidentEdges.mp e.property
      change G.Incides (M.vertex u) e.val.val at h
      simpa only [Equiv.apply_symm_apply] using h))⟩
    left_inv e := Subtype.ext (M.edge.symm_apply_apply e.val)
    right_inv e := Subtype.ext (M.edge.apply_symm_apply e.val)
  }
  exact (Fintype.card_coe _).symm.trans ((Fintype.card_congr eqv).trans (Fintype.card_coe _))

variable [Fintype E] [DecidableEq E]

/-- Apply an exact palette colouring on the remaining local graph. -/
theorem extend_from_exact_palette {T : Finset E} (M : ExactInclusion H G Tᶜ) {q : ℕ}
    (C : G.ColouringOn T q) (hH : H.ExactPaletteColourable (fun u => (C.coloursAt (M.vertex u))ᶜ)) :
    G.EdgeColorable q := by
  obtain ⟨D, hD⟩ := hH
  apply C.extend_from_unused (M.transfer D)
  intro v i hi
  obtain ⟨u, rfl, hcol⟩ := (M.transfer_mem_coloursAt D v i).mp hi
  rw [hD u] at hcol
  exact hcol

end ExactInclusion

end Stiebitz.Multigraph
