import StiebitzOverfull.BoundaryAllCuts

/-! Compatibility of the full cut inequalities with the auxiliary pairing
of the odd labels in Appendix B. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Multigraph

variable {L P : Type} [Fintype L] [DecidableEq L] [Fintype P]

/-- In the graph of auxiliary types, a cut meets a number of types with the
same parity as the sum of the targets at its labels. For a pairing, the
degree at a label is one exactly when its target is odd. -/
theorem auxiliary_type_cut_parity (A : Multigraph L P) (target : L → ZMod 2)
    (hdeg : ∀ i, (A.degree i : ZMod 2) = target i) (I : Finset L) :
    ((A.cutEdges I).card : ZMod 2) = ∑ i ∈ I, target i := by
  have h := congrArg (fun n : ℕ => (n : ZMod 2)) (A.sum_degree_eq_twice_inside_add_cut I)
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hdeg,
    show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add] at h
  exact h.symm

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (F : Multigraph V E)

/-- Adding `q` edges per crossing auxiliary type gives the forbidden-class
inequality for every original endpoint and every crossing auxiliary class.
If exactly one type crosses, the odd-cut bound supplies the second `q`.
If at least two cross, the auxiliary edges alone supply it. -/
theorem full_boundary_augmented_cut_bounds {q r : ℕ} (O : Finset V) (labels : V → Option L)
    (T : Finset V) (I : Finset (Option L)) (hT : T ⊆ exceptionalVertices O labels)
    (hOutside : ∀ v ∉ O, labels v = none) (hd : F.maxDegree ≤ q) (hoc : F.OddCapacity q)
    (haux : boundaryShoreParity O labels T I = (r : ZMod 2)) :
    let J := (F.withPrivateLeaves q O).boundaryGraph (Sum.elim labels (fun _ => none))
    let B := F.boundaryLabelShore q O labels T I
    (∀ v, J.cutDegree B v ≤ q) →
      (∀ v, 2 * J.cutDegree B v ≤ (J.cutEdges B).card + r * q) ∧
      (0 < r → 2 * q ≤ (J.cutEdges B).card + r * q) := by
  dsimp only
  intro hcap
  obtain ⟨hodd, heven⟩ := F.full_boundary_label_cut_bounds O labels T I hT hOutside hd hoc
  rcases r with _ | r
  · constructor
    · simpa using heven (haux.trans Nat.cast_zero)
    · simp
  · have hb : 2 * q ≤
          (((F.withPrivateLeaves q O).boundaryGraph (Sum.elim labels (fun _ => none))).cutEdges
            (F.boundaryLabelShore q O labels T I)).card + (r + 1) * q := by
      by_cases hr : r = 0
      · subst r
        have hcut := hodd (haux.trans Nat.cast_one)
        simpa only [zero_add, one_mul, two_mul] using Nat.add_le_add_right hcut q
      · exact (Nat.mul_le_mul_right q (by omega : 2 ≤ r + 1)).trans (Nat.le_add_left _ _)
    exact ⟨fun v => (Nat.mul_le_mul_left 2 (hcap v)).trans hb, fun _ => hb⟩

end Stiebitz.Multigraph
