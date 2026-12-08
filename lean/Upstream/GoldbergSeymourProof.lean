import Upstream.GoldbergSeymourBridge
import StiebitzOverfull.Results
import StiebitzOverfull.EdmondsApproximation
import StiebitzOverfull.AxiomAudit
import Tablet.ThmGS

open scoped BigOperators

namespace Stiebitz

theorem goldbergSeymour_bound : GoldbergSeymourBound := goldbergSeymour_from_tablet @ThmGS

theorem quarterDensity_of_palette_reduction (palettes : RegularPaletteReduction) :
    QuarterDensityTheorem := quarterDensity_of_regular_obligations goldbergSeymour_bound palettes

/-- The odd-cut description of the perfect-matching polytope, obtained by
    rounding and applying the checked Goldberg–Seymour theorem. -/
theorem Multigraph.matchingLaw_of_oddCuts {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Multigraph V E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (hvertices : ∀ v, ∑ e ∈ G.incidentEdges v, x e = 1)
    (hcuts : ∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.cutEdges S, x e) :
    G.MatchingLaw x :=
  G.matchingLaw_of_goldbergSeymour goldbergSeymour_bound x hx hvertices hcuts

#audit_mathlib_axioms goldbergSeymour_bound
#audit_mathlib_axioms quarterDensity_of_palette_reduction
#audit_mathlib_axioms Multigraph.matchingLaw_of_oddCuts

end Stiebitz
