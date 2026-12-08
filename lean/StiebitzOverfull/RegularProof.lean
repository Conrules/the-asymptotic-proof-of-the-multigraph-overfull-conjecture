import StiebitzOverfull.Contracts
import StiebitzOverfull.PaletteAssembly

/-! The critical-prefix and palette reduction in §3. -/

namespace Stiebitz

/-- The consequence of Goldberg–Seymour used in §3. Its use appears as a theorem
    parameter until a checked proof of this external result is available. -/
def GoldbergSeymourBound : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (q : ℕ),
    G.maxDegree ≤ q → G.OddCapacity q → G.EdgeColorable (q + 1)

open scoped Classical

/-- An uncolourable first prefix of the graph outside a reserved block. -/
structure CriticalPrefix {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    (T : Multigraph V E) (q : ℕ) where
  copies : Finset E
  last : E
  last_mem : last ∈ copies
  uncolourable : ¬(T.onEdges copies).EdgeColorable q
  without_last : (T.onEdges (copies.erase last)).EdgeColorable q
  degree_loss : ∀ v, T.degree v ≤ (T.onEdges copies).degree v + 1

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Three separate colouring obligations of §3, with the initial partition
    represented by its reserved block. `small` and `large` apply to an actual
    first failing prefix. The final boundary may be rebalanced or enlarged
    by adding within-side edges before its exact palettes are prescribed. -/
structure ReservedBlockPlan (R : Multigraph V E) (q μ : ℕ) where
  reserve : Finset V
  small : 2 * μ * reserveᶜ.card < q →
    ∀ F : CriticalPrefix (R.withoutInside reserve) q,
      ∃ P : ((R.withoutInside reserve).onEdges F.copies).PalettePlan q,
        P.Solvable _
  large : q ≤ 2 * μ * reserveᶜ.card →
    ∀ F : CriticalPrefix (R.withoutInside reserve) q,
      ∃ P : ((R.withoutInside reserve).onEdges F.copies).PalettePlan q,
        P.Solvable _
  finish : (R.withoutInside reserve).EdgeColorable q →
    ∃ P : R.PalettePlan q, (R.insideEdges reserve)ᶜ ⊆ P.boundary ∧ P.Solvable R

/-- Once the weighted partition, boundary, balancing and prescribed-palette
    steps construct the reserved-block plans, the remainder of the regular proof applies. -/
def RegularPaletteReduction : Prop :=
  ∃ D₀ : ℕ, 64 ≤ D₀ ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (R : Multigraph V E) (q μ : ℕ),
      0 < μ → Even R.order → R.Regular q → R.maxMultiplicity ≤ μ → R.OddCutsAtLeast q →
      μ * D₀ ≤ q → 4 * μ * R.order ≤ 20 * q + 19 * μ →
      Nonempty (ReservedBlockPlan R q μ)

/-- Kernel-checked proof of §3 from its external bound and the three local palette steps. -/
theorem regularLarge_of_palette_reduction (hgold : GoldbergSeymourBound)
    (hreduce : RegularPaletteReduction) : RegularLargeTheorem := by
  classical
  obtain ⟨D₀, hD₀, hplan⟩ := hreduce
  refine ⟨D₀, hD₀, ?_⟩
  intro V E _ _ _ R q μ hμ heven hreg hmult hcut hD horder
  obtain ⟨plan⟩ := hplan R q μ hμ heven hreg hmult hcut hD horder
  let T := R.withoutInside plan.reserve
  have hT : T.EdgeColorable q := by
    by_contra hnot
    have hdeg : R.maxDegree ≤ q := (R.maxDegree_le_iff q).mpr fun v => (hreg v).le
    have hcap : R.OddCapacity q := (hreg.oddCutsAtLeast_iff_oddCapacity R).mp hcut
    have hTdeg : T.maxDegree ≤ q := (R.onEdges_maxDegree_le (R.insideEdges plan.reserve)ᶜ).trans hdeg
    have hTcap : T.OddCapacity q := R.onEdges_oddCapacity (R.insideEdges plan.reserve)ᶜ hcap
    obtain ⟨s, e, he, hbad, hdel, hnear⟩ := T.exists_first_failing_prefix (hgold T q hTdeg hTcap) hnot
    let F : CriticalPrefix T q := ⟨s, e, he, hbad, hdel, hnear⟩
    have hproblem : ∃ P : (T.onEdges s).PalettePlan q, P.Solvable (T.onEdges s) := by
      by_cases hsmall : 2 * μ * plan.reserveᶜ.card < q
      · exact plan.small hsmall F
      · exact plan.large (Nat.not_lt.mp hsmall) F
    obtain ⟨P, hp⟩ := hproblem
    exact hbad (P.edgeColorable (T.onEdges s) hp)
  obtain ⟨P, _, hP⟩ := plan.finish hT
  exact (hreg.oneFactorization_iff_edgeColorable R).mpr (P.edgeColorable R hP)

end Stiebitz
