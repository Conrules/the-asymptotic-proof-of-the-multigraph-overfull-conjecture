import StiebitzOverfull.Contracts

/-! The paper's reduction from the regular theorem to the general theorem. -/

namespace Stiebitz

theorem quarterDensity_of_completion_and_regular
    (complete : BoundedCompletion) (regularLarge : RegularLargeTheorem) :
    QuarterDensityTheorem := by
  obtain ⟨D₀, hD₀, regular⟩ := regularLarge
  refine ⟨4 * D₀, ?_⟩
  intro V E _ _ _ G horder hdensity
  rw [G.chromaticIndex_eq_maxDegree_iff]
  refine ⟨fun h => h.oddCapacity G, ?_⟩
  intro hcap
  by_cases hμ : G.maxMultiplicity = 0
  · have := G.isEmpty_of_maxMultiplicity_eq_zero hμ
    exact G.edgeColorable_of_isEmpty _
  have hμpos : 0 < G.maxMultiplicity := Nat.pos_of_ne_zero hμ
  have hq₄ : 4 * (G.maxMultiplicity * D₀) ≤ 4 * G.maxDegree := by
    calc
      _ = G.maxMultiplicity * (4 * D₀) := by ac_rfl
      _ ≤ G.maxMultiplicity * G.order := Nat.mul_le_mul_left _ horder
      _ ≤ _ := hdensity
  have hq : G.maxMultiplicity * D₀ ≤ G.maxDegree := by omega
  have h64 : 64 * G.maxMultiplicity ≤ G.maxDegree := by
    rw [Nat.mul_comm 64]
    exact (Nat.mul_le_mul_left _ hD₀).trans hq
  obtain ⟨R⟩ := complete G G.maxDegree G.maxMultiplicity hμpos le_rfl le_rfl h64 hdensity hcap
  let := R.finiteVertices
  let := R.decidableVertices
  let := R.finiteCopies
  have hr := regular R.graph G.maxDegree G.maxMultiplicity hμpos R.even_order R.regular
    R.multiplicity_bound R.odd_cuts hq R.order_bound
  exact R.embed.edgeColorable (hr.edgeColorable R.graph)

end Stiebitz
