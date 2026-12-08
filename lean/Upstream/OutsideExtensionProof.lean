import Upstream.BalanceBridge
import StiebitzOverfull.RegularOutsideExtension
import StiebitzOverfull.AxiomAudit

/-! The exact large-prefix extension from the checked colour-balancing proof. -/

namespace Stiebitz

theorem outsideBoundaryExtension_theorem : OutsideBoundaryExtension :=
  outsideBoundaryExtension_of_balancing colourClassBalancing_theorem

#audit_mathlib_axioms outsideBoundaryExtension_theorem

end Stiebitz
