import Upstream.CFSEdmondsBridge
import StiebitzOverfull.AxiomAudit
import Overfull.V64MatchingDistribution

/-! Match the exact Edmonds proposition used by the upstream development. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz

private theorem cfsBoundaryCopies_eq {V E : Type} [Fintype E]
    (H : Overfull.V64.Multigraph V E) (S : Finset V) :
    Multigraph.cfsBoundaryCopies H S = H.boundaryEdges S := by
  ext e
  simp [Multigraph.cfsBoundaryCopies, Overfull.V64.Multigraph.boundaryEdges, H.crosses_iff_ends]

theorem cfsEdmonds_of_goldbergSeymour (hgold : GoldbergSeymourBound) :
    Overfull.V64.EdmondsMatchingPolytopeTheorem := by
  classical
  intro V E _ _ H x hx hv hcut
  obtain ⟨ι, hι, M, p, hM, hp0, hp1, hpx⟩ :=
    cfsMatchingPolytope_of_goldbergSeymour hgold V E H x hx hv
      (by intro S hS; rw [cfsBoundaryCopies_eq]; exact hcut S hS)
  exact ⟨ι, hι, M, p, hM, hp0, hp1, hpx⟩

#audit_mathlib_axioms cfsEdmonds_of_goldbergSeymour

end Stiebitz
