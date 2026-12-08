import StiebitzOverfull.OverfullSets
import StiebitzOverfull.RegularizationCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact comparison with the sharper integer threshold of the upstream
regular multigraph theorem. This comparison does not require an external library. -/

open Finset

namespace Stiebitz

/-- The integer-threshold regular result used as an alternate route to §3. -/
def RegularIntegerCutoff : Prop :=
  ∃ n₀ : ℕ, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (R : Multigraph V E) (q μ : ℕ),
    n₀ ≤ R.order → 0 < μ → R.maxMultiplicity ≤ μ → R.Regular q → R.NoOverfull q →
    μ * (2 * (R.order / 10) - 1) < q → R.OneFactorization q

theorem integer_cutoff_of_quarter_additive {n q μ : ℕ}
    (hμ : 0 < μ) (hq : 0 < q) (hc : 4 * μ * n ≤ 20 * q + 19 * μ) :
    μ * (2 * (n / 10) - 1) < q := by
  let k := n / 10
  by_cases hk : k = 0
  · change μ * (2 * k - 1) < q
    simpa [hk] using hq
  · have hn : 10 * k ≤ n := by dsimp [k]; omega
    have h10 := Nat.mul_le_mul_left (4 * μ) hn
    have h40 : 40 * (μ * k) ≤ 20 * q + 19 * μ := by
      calc
        _ = (4 * μ) * (10 * k) := by ring
        _ ≤ _ := h10.trans hc
    by_contra! hbad
    change q ≤ μ * (2 * k - 1) at hbad
    have hsum : (2 * k - 1) + 1 = 2 * k := by omega
    have hsum' : 20 * (μ * (2 * k - 1)) + 20 * μ = 40 * (μ * k) := by
      calc
        _ = 20 * μ * ((2 * k - 1) + 1) := by ring
        _ = _ := by rw [hsum]; ring
    have hb := Nat.mul_le_mul_left 20 hbad
    omega

/-- Formal threshold transfer. In particular the paper's additive `19/4`
    fits strictly within the stronger integer cutoff, including equality in
    the hypothesis `4 μ n ≤ 20 q + 19 μ`. -/
theorem regularLarge_of_integer_cutoff (cutoff : RegularIntegerCutoff) : RegularLargeTheorem := by
  classical
  obtain ⟨n₀, hc⟩ := cutoff
  refine ⟨max 64 n₀, le_max_left _ _, ?_⟩
  intro V E _ _ _ R q μ hμ _ hreg hmult hcuts hD hbound
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty E := ⟨fun e => hV.false (R.tail e)⟩
    exact (hreg.oneFactorization_iff_edgeColorable R).mpr (R.edgeColorable_of_isEmpty q)
  have hm : 64 * μ ≤ q := by
    rw [Nat.mul_comm 64]
    exact (Nat.mul_le_mul_left _ (le_max_left _ _)).trans hD
  have hq : 0 < q := by omega
  obtain ⟨v⟩ := hV
  have hupper : q ≤ μ * (R.order - 1) := by
    have h := R.sum_multiplicity_le_of_mem hmult (Finset.mem_univ v)
    rw [← R.degree_eq_sum_multiplicity, hreg v, Finset.card_univ] at h
    exact h
  have hN : n₀ ≤ R.order := by
    have hz : μ * n₀ ≤ μ * (R.order - 1) :=
      ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans hD).trans hupper
    exact (Nat.le_of_mul_le_mul_left hz hμ).trans (Nat.sub_le _ _)
  have hdeg : R.maxDegree ≤ q := (R.maxDegree_le_iff _).mpr fun v => (hreg v).le
  have hcap : R.OddCapacity q := (hreg.oddCutsAtLeast_iff_oddCapacity R).mp hcuts
  exact hc R q μ hN hμ hmult hreg ((R.noOverfull_iff_oddCapacity hdeg).mpr hcap)
    (integer_cutoff_of_quarter_additive hμ hq hbound)

end Stiebitz
