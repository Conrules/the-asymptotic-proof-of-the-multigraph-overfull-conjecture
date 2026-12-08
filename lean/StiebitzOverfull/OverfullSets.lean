import StiebitzOverfull.Contracts

/-! Equivalence of the induced-subgraph test and the odd-set formulation. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

/-- No induced subgraph is overfull relative to the colour budget `q`. Every
    subgraph on the same vertex set has at most the induced edge count. -/
def NoOverfull (q : ℕ) : Prop := ∀ S : Finset V, (G.insideEdges S).card ≤ q * (S.card / 2)

omit [Fintype V] in
theorem noOverfull_iff_all_edge_subsets {q : ℕ} :
    G.NoOverfull q ↔ ∀ (S : Finset V) (A : Finset E),
      A ⊆ G.insideEdges S → A.card ≤ q * (S.card / 2) :=
  ⟨fun h S _ hA => (Finset.card_le_card hA).trans (h S), fun h S => h S _ Subset.rfl⟩

theorem insideEdges_twice_le_degree_budget {q : ℕ} (h : G.maxDegree ≤ q) (S : Finset V) :
    2 * (G.insideEdges S).card ≤ q * S.card := by
  have hsum : ∑ v ∈ S, G.degree v ≤ q * S.card := by
    calc
      _ ≤ ∑ _v ∈ S, q :=
        Finset.sum_le_sum (fun v _ => (G.degree_le_maxDegree v).trans h)
      _ = _ := by simp [Nat.mul_comm]
  rw [G.sum_degree_eq_twice_inside_add_cut] at hsum
  omega

theorem noOverfull_iff_oddCapacity {q : ℕ} (h : G.maxDegree ≤ q) :
    G.NoOverfull q ↔ G.OddCapacity q := by
  constructor
  · intro hn S hS
    obtain ⟨k, hk⟩ := hS
    have hsplit : S.card - 1 = 2 * (S.card / 2) := by omega
    rw [hsplit, show q * (2 * (S.card / 2)) = 2 * (q * (S.card / 2)) by ac_rfl]
    exact Nat.mul_le_mul_left _ (hn S)
  · intro hodd S
    rcases Nat.even_or_odd S.card with hS | hS
    · obtain ⟨k, hk⟩ := hS
      have hs : S.card = 2 * (S.card / 2) := by omega
      have hbound := G.insideEdges_twice_le_degree_budget h S
      have heq : q * S.card = 2 * (q * (S.card / 2)) := calc
        _ = q * (2 * (S.card / 2)) := congrArg (q * ·) hs
        _ = _ := by ac_rfl
      omega
    · have hbound := hodd S hS
      obtain ⟨k, hk⟩ := hS
      have hs : S.card - 1 = 2 * (S.card / 2) := by omega
      rw [hs, show q * (2 * (S.card / 2)) = 2 * (q * (S.card / 2)) by ac_rfl] at hbound
      omega

end Stiebitz.Multigraph

namespace Stiebitz

/-- The sufficiently large case at Stiebitz's original, strict degree threshold. -/
def StiebitzLargeTheorem : Prop :=
  ∃ n₀ : ℕ,
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      (G : Multigraph V E),
      n₀ ≤ G.order → G.maxMultiplicity * G.order < 3 * G.maxDegree →
      (G.chromaticIndex = G.maxDegree ↔ G.NoOverfull G.maxDegree)

theorem stiebitzLarge_of_quarterDensity (h : QuarterDensityTheorem) : StiebitzLargeTheorem := by
  obtain ⟨n₀, h⟩ := h
  refine ⟨n₀, ?_⟩
  intro V E _ _ _ G ho hd
  exact (h G ho (by omega)).trans (G.noOverfull_iff_oddCapacity le_rfl).symm

end Stiebitz
