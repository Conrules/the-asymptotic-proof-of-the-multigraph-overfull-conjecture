import Upstream.ManuscriptProof
import Upstream.BoundaryBasicProof
import Upstream.BoundaryAmbientProof

/-! The manuscript route through the two verified Appendix B theorems,
the exact palette extensions and the bounded regular completion. -/

namespace Stiebitz

theorem regularLarge_manuscript : RegularLargeTheorem :=
  regularLarge_of_positive_boundary boundaryAmbientCase_theorem

theorem quarterDensity_manuscript : QuarterDensityTheorem :=
  quarterDensity_of_positive_boundary boundaryAmbientCase_theorem

theorem stiebitzLarge_manuscript : StiebitzLargeTheorem :=
  stiebitzLarge_of_quarterDensity quarterDensity_manuscript

#audit_mathlib_axioms boundaryBasic_proof
#audit_mathlib_axioms boundaryAmbient_theorem
#audit_mathlib_axioms regularLarge_manuscript
#audit_mathlib_axioms quarterDensity_manuscript
#audit_mathlib_axioms stiebitzLarge_manuscript

end Stiebitz
