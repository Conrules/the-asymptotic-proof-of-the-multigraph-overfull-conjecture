import StiebitzOverfull.RegularSeedExtension
import Upstream.BalanceBridge

/-! The final seed extension in §3 follows from the verified balancing lemma.
The uniform palette input is part of the exact SeedPaletteExtension contract. -/

namespace Stiebitz

theorem seedPaletteExtension_theorem : SeedPaletteExtension :=
  seedPaletteExtension_of_balancing colourClassBalancing_theorem

#audit_mathlib_axioms seedPaletteExtension_theorem

end Stiebitz
