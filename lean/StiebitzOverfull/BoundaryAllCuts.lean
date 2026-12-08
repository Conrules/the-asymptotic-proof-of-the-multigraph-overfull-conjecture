import StiebitzOverfull.BoundaryContracts
import Mathlib.Data.ZMod.Basic

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype L] [DecidableEq L] (F : Multigraph V E)

/-- `some none` is the extra leaf/ambient label. An unlabelled original
vertex in `O` has result `none` and belongs to the exceptional set. -/
def boundaryFullLabel (q : ℕ) (O : Finset V) (labels : V → Option L) : V ⊕ F.PrivateLeaves q O → Option (Option L)
  | .inl v => if v ∈ O then (labels v).map some else some none
  | .inr _ => some none

/-- A shore specified by a subset of the exceptional vertices and a set
of whole labels. -/
noncomputable def boundaryLabelShore (q : ℕ) (O : Finset V) (labels : V → Option L)
    (T : Finset V) (I : Finset (Option L)) : Finset (V ⊕ F.PrivateLeaves q O) := by
  classical
  exact Multigraph.oldLift T (F.PrivateLeaves q O) ∪ univ.filter (fun v =>
    ∃ i ∈ I, F.boundaryFullLabel q O labels v = some i)

def boundaryTargetParity (O : Finset V) (labels : V → Option L) (ι : Option L) : ZMod 2 :=
  ι.elim (O.card : ZMod 2) (fun i => ((O.filter (fun v => labels v = some i)).card : ZMod 2))

def boundaryShoreParity (O : Finset V) (labels : V → Option L) (T : Finset V)
    (I : Finset (Option L)) : ZMod 2 := (T.card : ZMod 2) + ∑ i ∈ I, boundaryTargetParity O labels i

omit [DecidableEq E] [Fintype L] in
private theorem mem_boundaryLabelShore (q : ℕ) (O : Finset V) (labels : V → Option L)
    (T : Finset V) (I : Finset (Option L)) (x : V ⊕ F.PrivateLeaves q O) :
    x ∈ F.boundaryLabelShore q O labels T I ↔
      x ∈ Multigraph.oldLift T (F.PrivateLeaves q O) ∨
        (∃ i ∈ I, F.boundaryFullLabel q O labels x = some i) := by
  simp only [boundaryLabelShore, mem_union, mem_filter, mem_univ, true_and]

omit [DecidableEq E] [Fintype L] in
private theorem boundaryLabelShore_without_leaf (q : ℕ) (O : Finset V) (labels : V → Option L)
    (T : Finset V) (I : Finset (Option L)) (hI : none ∉ I) :
    F.boundaryLabelShore q O labels T I =
      Multigraph.oldLift (T ∪ O.filter (fun v => labels v ∈ I)) (F.PrivateLeaves q O) := by
  classical
  ext x
  rw [F.mem_boundaryLabelShore]
  cases x with
  | inr w => simp [Multigraph.oldLift, boundaryFullLabel, hI]
  | inl v =>
    by_cases hv : v ∈ O <;> cases hl : labels v <;>
      simp [Multigraph.oldLift, boundaryFullLabel, hv, hl, hI]

omit [Fintype E] [DecidableEq E] [Fintype L] in
private theorem no_leaf_boundaryParity_eq_card (O : Finset V) (labels : V → Option L)
    (T : Finset V) (I : Finset (Option L)) (hI : none ∉ I) (hT : T ⊆ exceptionalVertices O labels) :
    boundaryShoreParity O labels T I = ((T ∪ O.filter (fun v => labels v ∈ I)).card : ZMod 2) := by
  classical
  let B := O.filter (fun v => labels v ∈ I)
  have hd : Disjoint T B := by
    apply disjoint_left.mpr
    intro v hv hw
    have hn := (mem_filter.mp (hT hv)).2
    exact hI (hn ▸ (mem_filter.mp hw).2)
  rw [boundaryShoreParity, card_union_of_disjoint hd, Nat.cast_add]
  congr 1
  have hs : B.card = ∑ i ∈ I, (B.filter (fun v => labels v = i)).card :=
    card_eq_sum_card_fiberwise (fun _ hv => (mem_filter.mp hv).2)
  rw [hs, Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  cases i with
  | none => exact (hI hi).elim
  | some i =>
    have heq : B.filter (fun v => labels v = some i) = O.filter (fun v => labels v = some i) := by
      ext v
      simp only [B, mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · intro h
        exact ⟨⟨h.1, h.2.symm ▸ hi⟩, h.2⟩
    simp [boundaryTargetParity, heq]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
private theorem whole_boundaryParity_eq_zero (O : Finset V) (labels : V → Option L) :
    boundaryShoreParity O labels (exceptionalVertices O labels) univ = 0 := by
  classical
  have hs : O.card = ∑ i : Option L, (O.filter (fun v => labels v = i)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [Fintype.sum_option] at hs
  have hnone : O.filter (fun v => labels v = none) = exceptionalVertices O labels := by
    ext v
    simp only [exceptionalVertices, mem_filter]
  have he : (O.card : ZMod 2) = ((exceptionalVertices O labels).card : ZMod 2) +
      ∑ i : L, ((O.filter (fun v => labels v = some i)).card : ZMod 2) := by
    rw [hnone] at hs
    have hcast := congrArg (fun n : ℕ => (n : ZMod 2)) hs
    simpa only [Nat.cast_add, Nat.cast_sum] using hcast
  rw [boundaryShoreParity, Fintype.sum_option]
  simp only [boundaryTargetParity, Option.elim_none, Option.elim_some]
  let x : ZMod 2 := (O.card : ZMod 2)
  let y : ZMod 2 := (exceptionalVertices O labels).card
  let z : ZMod 2 := ∑ i : L, ((O.filter (fun v => labels v = some i)).card : ZMod 2)
  change y + (x + z) = 0
  change x = y + z at he
  rw [show y + (x + z) = x + (y + z) by ring, ← he, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

omit [Fintype E] [DecidableEq E] in
theorem boundaryTargetParity_complement (O : Finset V) (labels : V → Option L) (T : Finset V)
    (I : Finset (Option L)) (hT : T ⊆ exceptionalVertices O labels) :
    boundaryShoreParity O labels T I =
      boundaryShoreParity O labels ((exceptionalVertices O labels) \ T) Iᶜ := by
  classical
  have hwhole := whole_boundaryParity_eq_zero O labels
  have hs := card_sdiff_add_card_eq_card hT
  have hs' : (((exceptionalVertices O labels) \ T).card : ZMod 2) + (T.card : ZMod 2) =
      ((exceptionalVertices O labels).card : ZMod 2) := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod 2)) hs
  have hsum : (∑ i ∈ I, boundaryTargetParity O labels i) + (∑ i ∈ Iᶜ, boundaryTargetParity O labels i) =
      ∑ i, boundaryTargetParity O labels i := by
    rw [← sum_union disjoint_compl_right, union_compl]
  have hz : boundaryShoreParity O labels T I +
      boundaryShoreParity O labels ((exceptionalVertices O labels) \ T) Iᶜ = 0 := by
    calc
      _ = ((((exceptionalVertices O labels) \ T).card : ZMod 2) + (T.card : ZMod 2)) +
          ((∑ i ∈ I, boundaryTargetParity O labels i) + ∑ i ∈ Iᶜ, boundaryTargetParity O labels i) := by
        unfold boundaryShoreParity
        ac_rfl
      _ = 0 := by rw [hs', hsum]; exact hwhole
  let x := boundaryShoreParity O labels T I
  let y := boundaryShoreParity O labels ((exceptionalVertices O labels) \ T) Iᶜ
  change x + y = 0 at hz
  change x = y
  have hx : y + y = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  calc
    x = x + (y + y) := by rw [hx, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = y := by rw [hz, zero_add]

omit [DecidableEq E] in
private theorem boundaryLabelShore_compl (q : ℕ) (O : Finset V) (labels : V → Option L) (T : Finset V)
    (I : Finset (Option L)) (hT : T ⊆ exceptionalVertices O labels) :
    (F.boundaryLabelShore q O labels T I)ᶜ =
      F.boundaryLabelShore q O labels ((exceptionalVertices O labels) \ T) Iᶜ := by
  classical
  ext x
  rw [mem_compl, F.mem_boundaryLabelShore, F.mem_boundaryLabelShore]
  cases x with
  | inr w => simp [Multigraph.oldLift, boundaryFullLabel]
  | inl v =>
    have hP : v ∈ T → v ∈ O ∧ labels v = none := fun h => mem_filter.mp (hT h)
    by_cases hv : v ∈ O <;> cases hl : labels v <;>
      simp [Multigraph.oldLift, boundaryFullLabel, exceptionalVertices, hv, hl] at hP ⊢ <;>
      tauto

omit [Fintype L] in
private theorem no_leaf_label_cut_bounds {q : ℕ} (O : Finset V) (labels : V → Option L) (T : Finset V)
    (I : Finset (Option L)) (hT : T ⊆ exceptionalVertices O labels) (hI : none ∉ I)
    (hOutside : ∀ v ∉ O, labels v = none) (hd : F.maxDegree ≤ q) (hoc : F.OddCapacity q) :
    let J := (F.withPrivateLeaves q O).boundaryGraph (Sum.elim labels (fun _ => none))
    let B := F.boundaryLabelShore q O labels T I
    (boundaryShoreParity O labels T I = 1 → q ≤ (J.cutEdges B).card) ∧
      (boundaryShoreParity O labels T I = 0 → ∀ v, 2 * J.cutDegree B v ≤ (J.cutEdges B).card) := by
  classical
  let X := T ∪ O.filter (fun v => labels v ∈ I)
  have hX : X ⊆ O := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact (mem_filter.mp (hT h)).1
    · exact (mem_filter.mp h).1
  have hMembership (v : V) {i : L} (hi : labels v = some i) : v ∈ X ↔ some i ∈ I := by
    have hv : v ∈ O := by by_contra h; rw [hOutside v h] at hi; cases hi
    have hn : v ∉ T := by intro h; have h' := (mem_filter.mp (hT h)).2; rw [hi] at h'; cases h'
    simp [X, hi, hv, hn]
  have hwhole : ∀ u v i, (Sum.elim labels (fun (_ : F.PrivateLeaves q O) => none)) u = some i →
      (Sum.elim labels (fun (_ : F.PrivateLeaves q O) => none)) v = some i →
        (u ∈ Multigraph.oldLift X (F.PrivateLeaves q O) ↔ v ∈ Multigraph.oldLift X (F.PrivateLeaves q O)) := by
    rintro (u | u) (v | v) i hu hv
    · simpa [Multigraph.oldLift] using (hMembership u hu).trans (hMembership v hv).symm
    · cases hv
    · cases hu
    · cases hu
  have H := F.privateLeafBoundary_cut_bounds O hd hoc hX _ hwhole
  dsimp only
  rw [F.boundaryLabelShore_without_leaf q O labels T I hI, no_leaf_boundaryParity_eq_card O labels T I hI hT]
  exact ⟨fun h => H.1 (ZMod.natCast_eq_one_iff_odd.mp h), fun h => H.2 (ZMod.natCast_eq_zero_iff_even.mp h)⟩

/-- The full labelled-cut inequality in Appendix B, including shores
that contain the extra ambient or leaf label. -/
theorem full_boundary_label_cut_bounds {q : ℕ} (O : Finset V) (labels : V → Option L) (T : Finset V)
    (I : Finset (Option L)) (hT : T ⊆ exceptionalVertices O labels)
    (hOutside : ∀ v ∉ O, labels v = none) (hd : F.maxDegree ≤ q) (hoc : F.OddCapacity q) :
    let J := (F.withPrivateLeaves q O).boundaryGraph (Sum.elim labels (fun _ => none))
    let B := F.boundaryLabelShore q O labels T I
    (boundaryShoreParity O labels T I = 1 → q ≤ (J.cutEdges B).card) ∧
      (boundaryShoreParity O labels T I = 0 → ∀ v, 2 * J.cutDegree B v ≤ (J.cutEdges B).card) := by
  classical
  by_cases hn : none ∈ I
  · let J := (F.withPrivateLeaves q O).boundaryGraph (Sum.elim labels (fun _ => none))
    let B := F.boundaryLabelShore q O labels T I
    have hT' : (exceptionalVertices O labels) \ T ⊆ exceptionalVertices O labels := sdiff_subset
    have H := F.no_leaf_label_cut_bounds O labels ((exceptionalVertices O labels) \ T) Iᶜ hT'
      (by simpa using hn) hOutside hd hoc
    dsimp only at H
    rw [← boundaryTargetParity_complement O labels T I hT, ← F.boundaryLabelShore_compl q O labels T I hT] at H
    have hc : J.cutEdges Bᶜ = J.cutEdges B := J.cutEdges_compl B
    have hdegree (v : V ⊕ F.PrivateLeaves q O) : J.cutDegree Bᶜ v = J.cutDegree B v := by
      unfold Multigraph.cutDegree
      rw [hc]
    change _ ∧ _ at H
    have Ho := H.1
    have He := H.2
    change (boundaryShoreParity O labels T I = 1 → q ≤ (J.cutEdges Bᶜ).card) at Ho
    change (boundaryShoreParity O labels T I = 0 → ∀ v, 2 * J.cutDegree Bᶜ v ≤ (J.cutEdges Bᶜ).card) at He
    rw [hc] at Ho
    simp_rw [hdegree, hc] at He
    exact ⟨Ho, He⟩
  · exact F.no_leaf_label_cut_bounds O labels T I hT hn hOutside hd hoc

end Stiebitz.Multigraph
