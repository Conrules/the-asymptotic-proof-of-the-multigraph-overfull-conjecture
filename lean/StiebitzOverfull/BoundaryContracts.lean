import StiebitzOverfull.BoundaryInitialBridge
import StiebitzOverfull.PaletteParity
import Mathlib.Data.Rat.Defs

/-! Exact statements of the two boundary-colouring lemmas in Appendix B.
The graph construction and cut inequalities are verified separately. -/

namespace Stiebitz

open Finset

def boundarySwitchWeight : ℚ := 1 / 100
def boundaryRecordLimit : ℕ := 5 * 10 ^ 5
def boundaryReserveFraction : ℚ := (boundarySwitchWeight / 10) ^ boundaryRecordLimit / 6
def boundaryEdgeFraction : ℚ := boundaryReserveFraction * boundarySwitchWeight / 10 ^ 8
def boundaryTolerance : ℚ := boundaryEdgeFraction / 6
def boundaryDegreeRatio : ℚ :=
  10 ^ 9 * ((boundaryRecordLimit : ℚ) + 1) ^ 2 / (boundaryEdgeFraction * boundaryReserveFraction)

/-- The original vertices in a specified block. `none` denotes an
unlabelled vertex, which is either exceptional or part of the ambient seed. -/
def labelledBlock {V L : Type} [Fintype V] [DecidableEq L] (labels : V → Option L) (i : L) : Finset V :=
  univ.filter (fun v => labels v = some i)

def exceptionalVertices {V L : Type} [Fintype V] [DecidableEq L] (O : Finset V)
    (labels : V → Option L) : Finset V := O.filter (fun v => labels v = none)

namespace Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (F : Multigraph V E)

/-- The boundary graph with explicit private leaf vertices and only the
copies outside the interiors of the labelled blocks. -/
noncomputable abbrev privateLeafBoundary (q : ℕ) (O : Finset V) {k : ℕ}
    (labels : V → Option (Fin k)) :=
  (F.withPrivateLeaves q O).boundaryGraph (Sum.elim labels (fun _ => none))

/-- The exact output of the boundary lemma, with a separate set of old
vertices required to be covered in every colour. -/
def BoundaryColourable (q : ℕ) (O : Finset V) {k : ℕ} (labels : V → Option (Fin k))
    (alwaysCovered : Finset V) : Prop :=
  ∃ C : (F.privateLeafBoundary q O labels).ColouringOn univ q,
    (∀ i : Fin k, ∀ colour : Fin q,
      ((labelledBlock labels i).filter (fun v => colour ∈ C.coloursAt (Sum.inl v))).card % 2 =
        (labelledBlock labels i).card % 2) ∧
    ∀ v ∈ alwaysCovered, ∀ colour : Fin q, colour ∈ C.coloursAt (Sum.inl v)

/-- Vertices in each block have near-full degree within that block. -/
def BoundaryBlocksDense (q : ℕ) {k : ℕ} (labels : V → Option (Fin k)) : Prop :=
  ∀ i : Fin k, ∀ v ∈ labelledBlock labels i,
    (1 - boundaryTolerance) * (q : ℚ) ≤
      ((F.onEdges (F.insideEdges (labelledBlock labels i))).degree v : ℚ)

end Multigraph

/-- Appendix B, boundary colouring without an ambient graph. The threshold
applies to the degree-to-multiplicity ratio, and all real edges count as
individual copies. -/
def BoundaryBasicTheorem : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (F : Multigraph V E) (q μ : ℕ) (k : ℕ) (labels : V → Option (Fin k)),
    let D : ℚ := (q : ℚ) / μ
    let U := exceptionalVertices univ labels
    1 ≤ μ → boundaryDegreeRatio ≤ D → (F.order : ℚ) ≤ 5 * D →
    F.maxDegree ≤ q → F.maxMultiplicity ≤ μ → F.OddCapacity q →
    1 ≤ k → k ≤ 4 → (U.card : ℚ) ≤ boundaryTolerance * D → F.BoundaryBlocksDense q labels →
    (k = 4 → ∀ v ∈ U, q - F.degree v ≤ 1) →
    (∃ e : E, (F.onEdges (univ.erase e)).EdgeColorable q) → F.BoundaryColourable q univ labels U

/-- Appendix B, boundary colouring with an ambient even-order regular
graph. `copies` is the edge set of the spanning graph `F`, and no copy
internal to the distinguished seed is in that set. -/
def BoundaryAmbientTheorem : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : Multigraph V E) (q μ : ℕ) (seed : Finset V) (copies : Finset E)
    (k : ℕ) (labels : V → Option (Fin k)),
    let D : ℚ := (q : ℚ) / μ
    let F := R.onEdges copies
    let O := seedᶜ
    let U := exceptionalVertices O labels
    1 ≤ μ → boundaryDegreeRatio ≤ D → Even R.order → R.Regular q → R.maxMultiplicity ≤ μ →
    (R.order : ℚ) ≤ 5 * D + 19 / 4 → D / 2 ≤ (seed.card : ℚ) →
    Disjoint copies (R.insideEdges seed) → F.OddCapacity q →
    (∃ e : ↥copies, (F.onEdges (univ.erase e)).EdgeColorable q) →
    (∀ v ∈ seed, (F.degree v : ℚ) ≤ boundaryTolerance * q ∧ labels v = none) →
    k ≤ 4 → (U.card : ℚ) ≤ boundaryTolerance * D → F.BoundaryBlocksDense q labels →
    F.BoundaryColourable q O labels ∅

end Stiebitz
