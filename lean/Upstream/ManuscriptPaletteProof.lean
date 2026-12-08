import Upstream.PaletteFixedManuscript
import StiebitzOverfull.PaletteBisectionRepair

/-! The manuscript proofs of both prescribed-palette theorems. -/

namespace Stiebitz

theorem uniformMultiplicityPalette_manuscript : UniformMultiplicityPalette :=
  uniformMultiplicityPalette_of_bisection fixedMultiplicityPalette_manuscript manuscript_uniform_bisection_step

#audit_mathlib_axioms fixedMultiplicityPalette_manuscript
#audit_mathlib_axioms uniformMultiplicityPalette_manuscript

end Stiebitz
