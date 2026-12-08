import StiebitzOverfull.Counting
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic

/-! Real edge marginals on the finite set of perfect matchings. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] (G : Multigraph V E)

def PerfectMatching (M : Finset E) : Prop :=
  ∀ v, (M ∩ G.incidentEdges v).card = 1

abbrev PerfectMatchings := {M : Finset E // G.PerfectMatching M}

noncomputable instance : Fintype G.PerfectMatchings := Fintype.ofFinite _

def MatchingLaw (x : E → ℝ) : Prop :=
  ∃ p : G.PerfectMatchings → ℝ,
    (∀ M, 0 ≤ p M) ∧ (∑ M, p M) = 1 ∧
      ∀ e, (∑ M, if e ∈ M.val then p M else 0) = x e

end Stiebitz.Multigraph
