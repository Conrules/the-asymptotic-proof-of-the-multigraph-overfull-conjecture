import StiebitzOverfull.CompletionConstruction
import StiebitzOverfull.CompletionSupply
import StiebitzOverfull.DeficitSplitting
import StiebitzOverfull.Main
import StiebitzOverfull.OverfullSets
import StiebitzOverfull.RegularProof

/-! The explicit dependency chain from the remaining local obligations to the two
    statements at the main theorem's degree threshold and the original threshold. -/

namespace Stiebitz

theorem boundedCompletion_of_deficit_split (split : DeficitSplittingTheorem) : BoundedCompletion :=
  boundedCompletion_of_split_and_supply split freshSupply_theorem

theorem deficitSplitting_theorem : DeficitSplittingTheorem := by
  classical
  intro V E _ _ _ G q hd hcap
  obtain ⟨left, right, hrow, hleft, hright, hleftTotal, hrightTotal, hshore⟩ :=
    G.exists_deficit_phase_split q hd hcap
  exact ⟨⟨left, right, hrow, hleft, hright, hleftTotal, hrightTotal, hshore⟩⟩

/-- The bounded regular-completion lemma of §2, with all its assumptions discharged. -/
theorem boundedCompletion_theorem : BoundedCompletion :=
  boundedCompletion_of_deficit_split deficitSplitting_theorem

theorem quarterDensity_of_local_obligations
    (split : DeficitSplittingTheorem)
    (goldbergSeymour : GoldbergSeymourBound) (palettes : RegularPaletteReduction) :
    QuarterDensityTheorem :=
  quarterDensity_of_completion_and_regular
    (boundedCompletion_of_deficit_split split)
    (regularLarge_of_palette_reduction goldbergSeymour palettes)

theorem stiebitzLarge_of_local_obligations
    (split : DeficitSplittingTheorem)
    (goldbergSeymour : GoldbergSeymourBound) (palettes : RegularPaletteReduction) :
    StiebitzLargeTheorem :=
  stiebitzLarge_of_quarterDensity (quarterDensity_of_local_obligations split goldbergSeymour palettes)

theorem quarterDensity_of_regular_obligations
    (goldbergSeymour : GoldbergSeymourBound) (palettes : RegularPaletteReduction) :
    QuarterDensityTheorem :=
  quarterDensity_of_completion_and_regular boundedCompletion_theorem
    (regularLarge_of_palette_reduction goldbergSeymour palettes)

theorem stiebitzLarge_of_regular_obligations
    (goldbergSeymour : GoldbergSeymourBound) (palettes : RegularPaletteReduction) :
    StiebitzLargeTheorem :=
  stiebitzLarge_of_quarterDensity (quarterDensity_of_regular_obligations goldbergSeymour palettes)

end Stiebitz
