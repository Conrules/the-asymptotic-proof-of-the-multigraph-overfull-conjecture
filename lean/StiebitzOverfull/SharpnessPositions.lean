import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Finite support calculations for the Petersen examples in the sharpness appendix. -/

namespace Stiebitz.Petersen

abbrev Vertex := Fin 10
abbrev Position := Fin 15

/-- Positions 0–4 are the outer cycle, 5–9 the inner cycle, and 10–14 the spokes. -/
def tail (p : Position) : Vertex := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4] p

def head (p : Position) : Vertex := ![1, 2, 3, 4, 0, 7, 8, 9, 5, 6, 5, 6, 7, 8, 9] p

def Cycle (p : Position) : Prop := p.val < 10

instance (p : Position) : Decidable (Cycle p) := inferInstanceAs (Decidable (p.val < 10))

def Incides (v : Vertex) (p : Position) : Prop := tail p = v ∨ head p = v

instance (v : Vertex) (p : Position) : Decidable (Incides v p) :=
  inferInstanceAs (Decidable (_ = v ∨ _ = v))

def Contained (S : Finset Vertex) (p : Position) : Prop := tail p ∈ S ∧ head p ∈ S

instance (S : Finset Vertex) (p : Position) : Decidable (Contained S p) :=
  inferInstanceAs (Decidable (_ ∈ S ∧ _ ∈ S))

theorem loopless : ∀ p : Position, tail p ≠ head p := by decide

theorem incident_count : ∀ v : Vertex,
    (Finset.univ.filter (Incides v)).card = 3 := by decide

theorem incident_cycle_count : ∀ v : Vertex,
    (Finset.univ.filter (fun p => Incides v p ∧ Cycle p)).card = 2 := by decide

theorem incident_spoke_count : ∀ v : Vertex,
    (Finset.univ.filter (fun p => Incides v p ∧ ¬ Cycle p)).card = 1 := by decide

theorem total_cycle_count : (Finset.univ.filter Cycle).card = 10 := by decide

end Stiebitz.Petersen

