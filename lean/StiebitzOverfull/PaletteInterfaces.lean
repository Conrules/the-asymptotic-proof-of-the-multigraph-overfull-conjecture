import StiebitzOverfull.SimpleBridge
import StiebitzOverfull.WeightedWalks

/-! Statements of the three prescribed-palette inputs and the simple-layer bridge. -/

open Finset

namespace Stiebitz

inductive PaletteGeometry (V : Type)
  | ordinary
  | bipartite (left : Finset V)

namespace PaletteGeometry

variable {V : Type} [Fintype V] [DecidableEq V]

def scale : PaletteGeometry V → ℕ
  | ordinary => Fintype.card V
  | bipartite A => max A.card Aᶜ.card

def admissible : PaletteGeometry V → V → V → Prop
  | ordinary, _, _ => True
  | bipartite A, u, v => u ∈ A ∧ v ∉ A

/-- In the bipartite setting every edge crosses the designated sides. -/
def respects (Adj : V → V → Prop) : PaletteGeometry V → Prop
  | ordinary => True
  | bipartite A => ∀ u v, Adj u v → (u ∈ A ↔ v ∉ A)

def hasWalks (K : PaletteGeometry V) (Adj : V → V → Prop) [DecidableRel Adj]
    (b : ℝ) (L : ℕ) : Prop :=
  ∀ u v, K.admissible u v → b * (K.scale : ℝ) ^ (L - 1) ≤ (walkCount Adj u L v : ℝ)

end PaletteGeometry

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

/-- The exact per-colour parity or balance and per-side omission conditions. -/
def PaletteColourConditions (P : V → Finset (Fin q)) (bound : ℝ) : PaletteGeometry V → Prop
  | .ordinary => ∀ i, Even ((univ : Finset V).filter fun v => i ∈ P v).card ∧
      (((univ : Finset V).filter fun v => i ∉ P v).card : ℝ) ≤ bound
  | .bipartite A => ∀ i, (A.filter fun v => i ∈ P v).card = (Aᶜ.filter fun v => i ∈ P v).card ∧
      ((A.filter fun v => i ∉ P v).card : ℝ) ≤ bound ∧
      ((Aᶜ.filter fun v => i ∉ P v).card : ℝ) ≤ bound

/-- Both omissions use cardinalities of finite sets. `vertexBound` and `colourBound`
    differ in the uniform multigraph version. -/
structure PaletteConditions (degree : V → ℕ) (P : V → Finset (Fin q))
    (K : PaletteGeometry V) (vertexBound colourBound : ℝ) : Prop where
  size : ∀ v, (P v).card = degree v
  vertex_limit : ∀ v, ((q - (P v).card : ℕ) : ℝ) ≤ vertexBound
  colour_limit : PaletteColourConditions P colourBound K

/-- The simple graph on pairs with multiplicity at least the positive cutoff `β μ`. -/
def Multigraph.heavyAdj (G : Multigraph V E) (β : ℝ) (μ : ℕ) (u v : V) : Prop :=
  u ≠ v ∧ β * μ ≤ (G.multiplicity u v : ℝ)

noncomputable instance (G : Multigraph V E) (β : ℝ) (μ : ℕ) : DecidableRel (G.heavyAdj β μ) :=
  Classical.decRel _

def Multigraph.ExactPaletteColourable (G : Multigraph V E) (P : V → Finset (Fin q)) : Prop :=
  ∃ C : G.ColouringOn univ q, ∀ v, C.coloursAt v = P v

/-- Chen–Folz–Shan's Theorem 2.3 from arXiv:2611.32763v2, as an explicit input. -/
def SimplePrescribedPalette : Prop :=
  ∀ (b : ℝ), 0 < b → ∀ (L : ℕ), Odd L → 3 ≤ L →
  ∃ (η : ℝ) (M : ℕ), 0 < η ∧ 0 < M ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj] (K : PaletteGeometry V)
      (q : ℕ) (P : V → Finset (Fin q)),
      0 < q → M ≤ K.scale → K.respects H.Adj → K.hasWalks H.Adj b L →
      PaletteConditions (fun v => H.degree v) P K (η * K.scale) (η * K.scale) →
      ∃ C : H.lineGraph.Coloring (Fin q), ∀ v i, i ∈ P v ↔
        ∃ e : H.edgeSet, v ∈ (e : Sym2 V) ∧ C e = i

/-- The fixed-multiplicity palette statement of Appendix A.2. -/
def FixedMultiplicityPalette : Prop :=
  ∀ (μ : ℕ), 0 < μ → ∀ (b : ℝ), 0 < b → ∀ (L : ℕ), Odd L → 3 ≤ L →
  ∃ (η : ℝ) (M : ℕ), 0 < η ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      (G : Multigraph V E) (K : PaletteGeometry V) (q : ℕ) (P : V → Finset (Fin q)),
      G.maxMultiplicity ≤ μ → M ≤ K.scale → K.respects G.simpleSupport.Adj →
      K.hasWalks G.simpleSupport.Adj b L →
      PaletteConditions G.degree P K (η * K.scale) (η * K.scale) → G.ExactPaletteColourable P

/-- The main proof uses the multiplicity-uniform version of Appendix A.3. The
    tolerance and order threshold are chosen before the multiplicity bound. -/
def UniformMultiplicityPalette : Prop :=
  ∀ (β b : ℝ), 0 < β → β ≤ 1 → 0 < b → ∀ (L : ℕ), Odd L → 3 ≤ L →
  ∃ (η : ℝ) (M : ℕ), 0 < η ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      (G : Multigraph V E) (K : PaletteGeometry V) (q μ : ℕ) (P : V → Finset (Fin q)),
      0 < μ → G.maxMultiplicity ≤ μ → M ≤ K.scale → K.respects G.simpleSupport.Adj →
      K.hasWalks (G.heavyAdj β μ) b L →
      PaletteConditions G.degree P K (η * μ * K.scale) (η * K.scale) → G.ExactPaletteColourable P

/-- An exact simple support colouring solves the labelled-copy palette instance. -/
theorem Multigraph.exactPalette_of_lineColouring (G : Multigraph V E) (hcap : G.maxMultiplicity ≤ 1)
    (P : V → Finset (Fin q)) (C : G.simpleSupport.lineGraph.Coloring (Fin q))
    (hC : ∀ v i, i ∈ P v ↔ ∃ e : G.simpleSupport.edgeSet, v ∈ (e : Sym2 V) ∧ C e = i) :
    G.ExactPaletteColourable P := by
  refine ⟨G.fromLineColouring hcap C, fun v => ?_⟩
  ext i
  exact (G.fromLineColouring_palette_iff hcap C v i).trans (hC v i).symm

/-- Instantiation of the simple palette theorem on any multiplicity-one graph of
    edge copies. This includes the degree and exact palette bridges. -/
theorem fixedPalette_one_of_simple (h : SimplePrescribedPalette)
    (b : ℝ) (hb : 0 < b) (L : ℕ) (hodd : Odd L) (hL : 3 ≤ L) :
    ∃ (η : ℝ) (M : ℕ), 0 < η ∧
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
        (G : Multigraph V E) (K : PaletteGeometry V) (q : ℕ) (P : V → Finset (Fin q)),
        0 < q → G.maxMultiplicity ≤ 1 → M ≤ K.scale → K.respects G.simpleSupport.Adj →
        K.hasWalks G.simpleSupport.Adj b L →
        PaletteConditions G.degree P K (η * K.scale) (η * K.scale) → G.ExactPaletteColourable P := by
  obtain ⟨η, M, hη, _, hsolve⟩ := h b hb L hodd hL
  refine ⟨η, M, hη, ?_⟩
  intro V E _ _ _ G K q P hq hcap hsize hgeom hwalk hpal
  have hdegree : ∀ v, (P v).card = G.simpleSupport.degree v := by
    intro v
    rw [G.support_degree_eq hcap]
    exact hpal.size v
  obtain ⟨C, hc⟩ := hsolve G.simpleSupport K q P hq hsize hgeom hwalk
    ⟨hdegree, hpal.vertex_limit, hpal.colour_limit⟩
  exact G.exactPalette_of_lineColouring hcap P C hc

end Stiebitz
