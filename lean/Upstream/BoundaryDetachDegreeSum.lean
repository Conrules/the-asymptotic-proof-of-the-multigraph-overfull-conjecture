import Upstream.BoundarySwitchProof

/-! The total degree on each label is preserved when boundary copies are detached. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype E]

/-- The degree sum on a shore depends on which endpoints of the named edges
lie in the shore, even if the vertices themselves are changed. -/
theorem sum_degree_eq_of_endpoint_membership (G : Multigraph V E) (J : Multigraph W E)
    (S : Finset V) (T : Finset W)
    (ht : ∀ e, J.tail e ∈ T ↔ G.tail e ∈ S)
    (hh : ∀ e, J.head e ∈ T ↔ G.head e ∈ S) :
    (∑ w ∈ T, J.degree w) = ∑ v ∈ S, G.degree v := by
  have hi : J.insideEdges T = G.insideEdges S := by
    ext e
    simp only [J.mem_insideEdges, G.mem_insideEdges, ht e, hh e]
  have hc : J.cutEdges T = G.cutEdges S := by
    ext e
    simp only [J.mem_cutEdges, G.mem_cutEdges, ht e, hh e]
  rw [J.sum_degree_eq_twice_inside_add_cut, G.sum_degree_eq_twice_inside_add_cut, hi, hc]

variable (G : Multigraph V E) {k : ℕ} (labels : V → Option (Fin k))
    (copies : Finset E) (anchor : Fin k)

/-- Detaching an incidence preserves its endpoint label, so the total degree
belonging to a label is identical on the actual and detached boundary. -/
theorem boundaryDetach_sum_degree (hubs : ∀ e ∈ copies,
      ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e) (i : Fin k) :
    let J := G.privatizeEnds (G.boundaryDetachSide labels copies)
    let lab := G.boundaryBalanceLabels labels copies anchor
    (∑ w ∈ labelledBlock lab i, J.degree w) =
      ∑ v ∈ labelledBlock labels i, G.degree v := by
  dsimp only
  apply G.sum_degree_eq_of_endpoint_membership
  · intro e
    simp only [labelledBlock, mem_filter, mem_univ, true_and]
    rw [(G.boundaryDetach_endpoint_labels labels copies anchor hubs e).1]
  · intro e
    simp only [labelledBlock, mem_filter, mem_univ, true_and]
    rw [(G.boundaryDetach_endpoint_labels labels copies anchor hubs e).2]

end Stiebitz.Multigraph
