import Upstream.CFSEdmondsProof
import Upstream.GoldbergSeymourProof
import StiebitzOverfull.Results
import Overfull.V64BoundaryAlternative

/-! Use the upstream regular theorem after supplying its matched-pair polytope input. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz

theorem regularLarge_from_cfs_and_goldbergSeymour (hgold : GoldbergSeymourBound) :
    RegularLargeTheorem :=
  regularLarge_of_integer_cutoff <| regularIntegerCutoff_from_cfs <|
    Overfull.V64.regular_of_edmonds (cfsEdmonds_of_goldbergSeymour hgold)

theorem quarterDensity_from_cfs_and_goldbergSeymour (hgold : GoldbergSeymourBound) :
    QuarterDensityTheorem :=
  quarterDensity_of_completion_and_regular boundedCompletion_theorem
    (regularLarge_from_cfs_and_goldbergSeymour hgold)

theorem stiebitzLarge_from_cfs_and_goldbergSeymour (hgold : GoldbergSeymourBound) :
    StiebitzLargeTheorem :=
  stiebitzLarge_of_quarterDensity (quarterDensity_from_cfs_and_goldbergSeymour hgold)

theorem regularLarge_theorem : RegularLargeTheorem :=
  regularLarge_from_cfs_and_goldbergSeymour goldbergSeymour_bound

theorem quarterDensity_theorem : QuarterDensityTheorem :=
  quarterDensity_from_cfs_and_goldbergSeymour goldbergSeymour_bound

theorem stiebitzLarge_theorem : StiebitzLargeTheorem :=
  stiebitzLarge_from_cfs_and_goldbergSeymour goldbergSeymour_bound

#audit_mathlib_axioms regularLarge_theorem
#audit_mathlib_axioms quarterDensity_theorem
#audit_mathlib_axioms stiebitzLarge_theorem

end Stiebitz

