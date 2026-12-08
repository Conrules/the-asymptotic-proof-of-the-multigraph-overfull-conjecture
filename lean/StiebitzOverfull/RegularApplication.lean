import StiebitzOverfull.RegularBoundaryInputs
import StiebitzOverfull.Results
import StiebitzOverfull.RegularPaletteParameters

/-! The manuscript's regular proof from the two concrete colouring tasks left
after constructing the weighted partitions and applying the ambient boundary
lemma. -/

namespace Stiebitz

open Finset

set_option maxHeartbeats 650000 in
/-- Both weighted partitions and the application of the ambient boundary lemma
are constructed in this proof. The remaining inputs are extending the resulting
large-prefix boundary colouring and colouring the final reserved block. -/
theorem regularLarge_of_ambient_and_extensions (goldberg : GoldbergSeymourBound)
    (ambient : BoundaryAmbientTheorem)
    (η : ℝ → ℕ → ℝ) (M : ℝ → ℕ → ℕ) (hη : ∀ b L, 0 < η b L)
    (extendOutside : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {P : RegularPartitionSchedule (boundaryTolerance : ℝ) (boundaryDegreeRatio : ℝ) η M}
      {R : Multigraph V E} {q μ : ℕ},
      ∀ (A : ReserveApplication P R q μ) (F : CriticalPrefix (R.withoutInside A.seed) q)
        (B : OutsideApplication A F),
      0 < μ → R.Regular q → R.maxMultiplicity ≤ μ →
      (OutsideApplication.flatGraph (F := F)).BoundaryColourable q A.seedᶜ B.labels ∅ →
      ((R.withoutInside A.seed).onEdges F.copies).EdgeColorable q)
    (finishSeed : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {P : RegularPartitionSchedule (boundaryTolerance : ℝ) (boundaryDegreeRatio : ℝ) η M}
      {R : Multigraph V E} {q μ : ℕ},
      ∀ A : ReserveApplication P R q μ,
      0 < μ → Even R.order → R.Regular q → R.maxMultiplicity ≤ μ →
      (R.withoutInside A.seed).EdgeColorable q → R.EdgeColorable q) :
    RegularLargeTheorem := by
  have hrat : 0 < boundaryTolerance := by
    unfold boundaryTolerance boundaryEdgeFraction boundaryReserveFraction boundarySwitchWeight
    positivity
  have hα : 0 < (boundaryTolerance : ℝ) := by exact_mod_cast hrat
  obtain ⟨P⟩ := exists_regularPartitionSchedule (boundaryTolerance : ℝ) (boundaryDegreeRatio : ℝ)
    η M hα hη
  refine ⟨P.cutoff, P.cutoff_ge, ?_⟩
  intro V E _ _ _ R q μ hμ heven hreg hmult hcut hcutoff horder
  classical
  apply (hreg.oneFactorization_iff_edgeColorable R).mpr
  by_cases hzero : R.order = 0
  · have hzV : IsEmpty V := Fintype.card_eq_zero_iff.mp hzero
    have hzE : IsEmpty E := Function.isEmpty R.tail
    exact R.edgeColorable_of_isEmpty q
  have hD : (P.cutoff : ℝ) ≤ (q : ℝ) / μ := by
    apply (le_div_iff₀ (show (0 : ℝ) < μ by exact_mod_cast hμ)).mpr
    exact_mod_cast (Nat.mul_comm _ _ ▸ hcutoff)
  have hN : (R.order : ℝ) ≤ 5 * ((q : ℝ) / μ) + 19 / 4 := by
    have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
    have h := (le_div_iff₀ hμ').mpr (show (R.order : ℝ) * μ ≤ 5 * (q : ℝ) + (19 / 4) * μ by
      have hc : (4 : ℝ) * μ * R.order ≤ 20 * (q : ℝ) + 19 * μ := by exact_mod_cast horder
      nlinarith only [hc])
    calc
      _ ≤ _ := h
      _ = _ := by rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hμ'.ne']
  have hBoundary : boundaryDegreeRatio ≤ (q : ℚ) / μ := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact P.boundary_ge.trans hD
  have hNRat : (R.order : ℚ) ≤ 5 * ((q : ℚ) / μ) + 19 / 4 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hN
  obtain ⟨A⟩ := exists_reserveApplication P R q μ hα hη hμ (Nat.pos_of_ne_zero hzero) hreg hmult hD hN
  let T := R.withoutInside A.seed
  apply finishSeed A hμ heven hreg hmult
  by_contra hnot
  have hdegree : R.maxDegree ≤ q := (R.maxDegree_le_iff _).mpr fun v => (hreg v).le
  have hcap : R.OddCapacity q := (hreg.oddCutsAtLeast_iff_oddCapacity R).mp hcut
  have hTdeg : T.maxDegree ≤ q := (R.onEdges_maxDegree_le (R.insideEdges A.seed)ᶜ).trans hdegree
  have hTcap : T.OddCapacity q := R.onEdges_oddCapacity (R.insideEdges A.seed)ᶜ hcap
  obtain ⟨s, e, he, hbad, hdel, hnear⟩ := T.exists_first_failing_prefix (goldberg T q hTdeg hTcap) hnot
  let F : CriticalPrefix T q := ⟨s, e, he, hbad, hdel, hnear⟩
  apply hbad
  by_cases hs : 2 * μ * A.seedᶜ.card < q
  · exact A.small_colourable_of_ambient ambient F hα rfl hμ hBoundary heven hreg hcap hmult hNRat hs
  · obtain ⟨B⟩ := exists_outsideApplication A F hα hη hμ hreg hmult hD hN (Nat.not_lt.mp hs)
    exact extendOutside A F B hμ hreg hmult
      (B.boundaryColourable_of_ambient ambient rfl hμ hBoundary heven hreg hcap hmult hNRat)

/-- The large-prefix task after both the actual partition and its ambient
boundary colouring have been constructed. -/
def OutsideBoundaryExtension : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
    {P : RegularPartitionSchedule (boundaryTolerance : ℝ) (boundaryDegreeRatio : ℝ) η M}
    {R : Multigraph V E} {q μ : ℕ},
    ∀ (A : ReserveApplication P R q μ) (F : CriticalPrefix (R.withoutInside A.seed) q)
      (B : OutsideApplication A F),
    0 < μ → R.Regular q → R.maxMultiplicity ≤ μ →
    UniformPaletteAt B.β B.b B.L (η B.b B.L) (M B.b B.L) →
    (OutsideApplication.flatGraph (F := F)).BoundaryColourable q A.seedᶜ B.labels ∅ →
    ((R.withoutInside A.seed).onEdges F.copies).EdgeColorable q

/-- The final-block task once the exterior admits a proper colouring. -/
def SeedPaletteExtension : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
    {P : RegularPartitionSchedule (boundaryTolerance : ℝ) (boundaryDegreeRatio : ℝ) η M}
    {R : Multigraph V E} {q μ : ℕ},
    ∀ A : ReserveApplication P R q μ,
    0 < μ → Even R.order → R.Regular q → R.maxMultiplicity ≤ μ →
    UniformPaletteAt A.β A.b A.L (η A.b A.L) (M A.b A.L) →
    (R.withoutInside A.seed).EdgeColorable q → R.EdgeColorable q

/-- The uniform palette theorem supplies the tolerances and the size
thresholds used when applying the weighted block theorem. -/
theorem regularLarge_of_partition_inputs (goldberg : GoldbergSeymourBound)
    (ambient : BoundaryAmbientTheorem) (uniform : UniformMultiplicityPalette)
    (extendOutside : OutsideBoundaryExtension) (finishSeed : SeedPaletteExtension) :
    RegularLargeTheorem := by
  obtain ⟨η, M, hη, hp⟩ := exists_uniformPaletteParameters uniform
  apply regularLarge_of_ambient_and_extensions goldberg ambient η M hη
  · intro V E _ _ _ _ P R q μ A F B hμ hreg hcap hboundary
    exact extendOutside A F B hμ hreg hcap
      (hp B.b B.β B.L B.β_pos B.β_le B.coefficient B.length_odd B.length_ge) hboundary
  · intro V E _ _ _ _ P R q μ A hμ heven hreg hcap hcolour
    exact finishSeed A hμ heven hreg hcap
      (hp A.b A.β A.L A.β_pos A.β_le A.coefficient A.length_odd A.length_ge) hcolour

/-- The manuscript's main statement follows from its remaining palette and
    boundary obligations and the Goldberg–Seymour bound. -/
theorem quarterDensity_of_partition_inputs (goldberg : GoldbergSeymourBound)
    (ambient : BoundaryAmbientTheorem) (uniform : UniformMultiplicityPalette)
    (extendOutside : OutsideBoundaryExtension) (finishSeed : SeedPaletteExtension) :
    QuarterDensityTheorem :=
  quarterDensity_of_completion_and_regular boundedCompletion_theorem
    (regularLarge_of_partition_inputs goldberg ambient uniform extendOutside finishSeed)

end Stiebitz
