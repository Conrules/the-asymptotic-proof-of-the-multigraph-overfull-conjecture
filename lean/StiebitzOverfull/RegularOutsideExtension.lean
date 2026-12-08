import StiebitzOverfull.RegularOutsideBalance
import StiebitzOverfull.RegularOutsidePalette
import StiebitzOverfull.RegularApplication

/-! Closing the large-prefix extension in the paper's regular proof. -/

open Finset
open scoped Classical

namespace Stiebitz

namespace OutsideApplication

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} {A : ReserveApplication P R q μ}
variable {F : CriticalPrefix (R.withoutInside A.seed) q} (B : OutsideApplication A F)

local notation "J" => augmented (F := F)
local notation "X" => flatGraph (F := F)
noncomputable local instance outsideDecidableEqExtension : DecidableEq ((X).PrivateLeafCopies q A.seedᶜ) := Classical.decEq _

set_option maxHeartbeats 850000 in
/-- The ambient boundary conclusion extends to a full colouring of the actual
large prefix by same-side insertion, balancing, and exact block palettes. -/
theorem finish_large_boundary (balance : ColourClassBalancing) (hμ : 0 < μ) (hreg : R.Regular q)
    (hmult : R.maxMultiplicity ≤ μ)
    (palette : UniformPaletteAt B.β B.b B.L (η B.b B.L) (M B.b B.L))
    (boundary : (X).BoundaryColourable q A.seedᶜ B.labels ∅) :
    ((R.withoutInside A.seed).onEdges F.copies).EdgeColorable q := by
  obtain ⟨C, hC, _⟩ := boundary
  let C₀ : (J).ColouringOn B.initialEdges q := (J).flattenLayer C
  have hcol (v : V) : C₀.coloursAt (.inl v) = C.coloursAt (.inl v) :=
    (J).flattenLayer_coloursAt C (.inl v)
  have hpar (i : Fin B.partition.blocks.card) (a : Fin q) :
      C₀.coveredCount a (B.blockShore i) % 2 = (B.blockShore i).card % 2 := by
    have hb : B.blockShore i = (labelledBlock B.labels i).map Function.Embedding.inl := by
      change (liftExterior A.seed (B.shore i)).map Function.Embedding.inl = _
      rw [← B.labelledBlock_eq_lift]
    unfold Multigraph.ColouringOn.coveredCount
    rw [hb, filter_map, card_map, card_map]
    simp only [Function.comp_def, Function.Embedding.inl_apply, hcol]
    exact hC i a
  obtain ⟨C₁, hkeep⟩ := B.exists_greedyBoundary hμ hreg C₀
  have hpar' (i : Fin B.partition.blocks.card) (a : Fin q) :
      C₁.coveredCount a (B.blockShore i) % 2 = (B.blockShore i).card % 2 :=
    (B.block_parity_of_greedy C₀ C₁ hkeep i a).trans (hpar i a)
  obtain ⟨D, hp, hb, ho⟩ := B.exists_balancedBoundary balance hμ hreg C₁ hpar'
  exact B.finish_balancedBoundary hμ hmult hreg palette D hp hb ho

end OutsideApplication

/-- Exact discharge of the manuscript's large-prefix extension assumption
from the colour balancing lemma. -/
theorem outsideBoundaryExtension_of_balancing (balance : ColourClassBalancing) :
    OutsideBoundaryExtension := by
  intro V E _ _ _ _ η M P R q μ A F B hμ hreg hmult hp hb
  exact B.finish_large_boundary balance hμ hreg hmult hp hb

end Stiebitz
