import StiebitzOverfull.BoundaryGreedy
import StiebitzOverfull.Palette

/-! The greedy insertion used for the within-side copies of the bipartite
blocks. The degree condition is imposed only on edges being inserted. -/

namespace Stiebitz.Multigraph

open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {G : Multigraph V E} {q : ℕ} {A : Finset E}

theorem ColouringOn.greedy_insert (C : G.ColouringOn A q) (B : Finset E) (hq : 0 < q)
    (hroom : ∀ e ∈ B, (G.onEdges (A ∪ B)).degree (G.tail e) +
      (G.onEdges (A ∪ B)).degree (G.head e) < q) :
    ∃ D : G.ColouringOn (A ∪ B) q,
      ∀ e : ↥A, D.colour ⟨e.val, mem_union_left _ e.property⟩ = C.colour e := by
  classical
  let J := G.onEdges (A ∪ B)
  let I := ↥(A ∪ B)
  let fixed : Finset I := univ.filter (fun e => e.val ∈ A)
  let add : Finset I := univ.filter (fun e => e.val ∈ B)
  let initial (e : I) : Fin q := if h : e.val ∈ A then C.colour ⟨e.val, h⟩ else ⟨0, hq⟩
  let allowed (_ : I) : Finset (Fin q) := univ
  have hproper (i : I) (hi : i ∈ fixed) (j : I) (hj : j ∈ fixed) (hne : i ≠ j)
      (hadj : J.AdjacentEdges i j) : initial i ≠ initial j := by
    have hiA : i.val ∈ A := (mem_filter.mp hi).2
    have hjA : j.val ∈ A := (mem_filter.mp hj).2
    simpa only [initial, dif_pos hiA, dif_pos hjA] using
      (C.proper (e := ⟨i.val, hiA⟩) (f := ⟨j.val, hjA⟩)
        (fun h => hne (Subtype.ext (congrArg (fun e : ↥A => e.val) h))) hadj)
  have hless (i : I) (hi : i ∈ add) :
      (univ.filter (fun j : I => j ≠ i ∧ J.AdjacentEdges i j)).card < (allowed i).card := by
    have hiB : i.val ∈ B := (mem_filter.mp hi).2
    have hsub : univ.filter (fun j : I => j ≠ i ∧ J.AdjacentEdges i j) ⊆
        J.incidentEdges (J.tail i) ∪ J.incidentEdges (J.head i) := by
      intro j hj
      obtain ⟨v, hv, hjv⟩ := (mem_filter.mp hj).2.2
      rcases hv with h | h
      · exact mem_union_left _ (J.mem_incidentEdges.mpr (h ▸ hjv))
      · exact mem_union_right _ (J.mem_incidentEdges.mpr (h ▸ hjv))
    rw [show (allowed i).card = q by simp [allowed]]
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans_lt (hroom i.val hiB)
  obtain ⟨c, hkeep, _, hc⟩ := exists_greedy_extension allowed J.AdjacentEdges
    (fun {_ _} => J.adjacentEdges_comm.mp) fixed add initial
    (fun _ _ => mem_univ _) hproper hless
  have halls (e : I) : e ∈ fixed ∪ add := by
    simpa only [fixed, add, mem_union, mem_filter, mem_univ, true_and] using e.property
  refine ⟨⟨c, fun {_ _} hne ha => hc _ (halls _) _ (halls _) hne ha⟩, ?_⟩
  intro e
  let e' : I := ⟨e.val, mem_union_left _ e.property⟩
  have hfixed : e' ∈ fixed := mem_filter.mpr ⟨mem_univ _, e.property⟩
  exact (hkeep e' hfixed).trans (by simp [initial, e', e.property])

end Stiebitz.Multigraph
