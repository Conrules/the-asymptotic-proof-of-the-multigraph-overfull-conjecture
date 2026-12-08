import StiebitzOverfull.Counting

/-!
# Statements of the large-order results

Source: `../quarter-density-multigraphs.tex`, labels `thm:main`, `thm:regular`,
and `lem:completion`. A positive multiplicity bound permits clearing all
denominators. Real threshold constants can be rounded up to natural constants.
-/

namespace Stiebitz

/-- The witness in the regular completion lemma, including its quantitative order bound. -/
structure CompletionPackage {V E : Type} (G : Multigraph V E) (q μ : ℕ) where
  vertices : Type
  copies : Type
  [finiteVertices : Fintype vertices]
  [decidableVertices : DecidableEq vertices]
  [finiteCopies : Fintype copies]
  graph : Multigraph vertices copies
  embed : G.Embedding graph
  even_order : Even graph.order
  regular : graph.Regular q
  multiplicity_bound : graph.maxMultiplicity ≤ μ
  odd_cuts : graph.OddCutsAtLeast q
  order_bound : 4 * μ * graph.order ≤ 20 * q + 19 * μ

/-- The bounded regular completion lemma, with `D = q / μ` cleared by `μ > 0`. -/
def BoundedCompletion : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (q μ : ℕ),
    0 < μ → G.maxDegree ≤ q → G.maxMultiplicity ≤ μ →
    64 * μ ≤ q → μ * G.order ≤ 4 * q → G.OddCapacity q →
    Nonempty (CompletionPackage G q μ)

/-- The paper's regular theorem with the complete arithmetic and cut hypotheses. -/
def RegularLargeTheorem : Prop :=
  ∃ D₀ : ℕ, 64 ≤ D₀ ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      (R : Multigraph V E) (q μ : ℕ),
      0 < μ → Even R.order → R.Regular q → R.maxMultiplicity ≤ μ → R.OddCutsAtLeast q →
      μ * D₀ ≤ q → 4 * μ * R.order ≤ 20 * q + 19 * μ → R.OneFactorization q

/-- The paper's main theorem with a single threshold for all multiplicities. -/
def QuarterDensityTheorem : Prop :=
  ∃ n₀ : ℕ,
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      (G : Multigraph V E),
      n₀ ≤ G.order → G.maxMultiplicity * G.order ≤ 4 * G.maxDegree →
      (G.chromaticIndex = G.maxDegree ↔ G.OddCapacity G.maxDegree)

end Stiebitz
