import StiebitzOverfull.BoundaryAmbientZero
import Upstream.GoldbergSeymourProof
import Upstream.CFSPaletteProof
import Upstream.OutsideExtensionProof
import Upstream.SeedPaletteProof

/-! The manuscript's regular completion and colouring proof from the
positive-active-block cases of its ambient boundary lemma. -/

namespace Stiebitz

theorem regularLarge_of_positive_boundary
    (boundary : ∀ k : ℕ, 0 < k → BoundaryAmbientCase k) : RegularLargeTheorem :=
  regularLarge_of_partition_inputs goldbergSeymour_bound (boundaryAmbient_of_positive_cases boundary)
    uniformMultiplicityPalette_theorem outsideBoundaryExtension_theorem seedPaletteExtension_theorem

theorem quarterDensity_of_positive_boundary
    (boundary : ∀ k : ℕ, 0 < k → BoundaryAmbientCase k) : QuarterDensityTheorem :=
  quarterDensity_of_completion_and_regular boundedCompletion_theorem
    (regularLarge_of_positive_boundary boundary)

#audit_mathlib_axioms regularLarge_of_positive_boundary
#audit_mathlib_axioms quarterDensity_of_positive_boundary

end Stiebitz
