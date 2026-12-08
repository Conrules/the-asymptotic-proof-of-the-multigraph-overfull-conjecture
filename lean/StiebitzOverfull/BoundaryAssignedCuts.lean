import StiebitzOverfull.BoundaryInitialParity
import StiebitzOverfull.BoundaryAuxiliaryCuts
import StiebitzOverfull.AxiomAudit

/-! Parities of the shores formed by merging labels and assigning exceptional
vertices. The assignment can change at any exceptional vertex. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E L K : Type} [Fintype V] [Fintype L]

noncomputable def boundaryAssignedShore (assigned : V → K) (I : Finset K) : Finset V :=
  univ.filter (fun v => assigned v ∈ I)

noncomputable def boundaryAssignedExceptional (labels : V → Option L) (assigned : V → K)
    (I : Finset K) : Finset V :=
  univ.filter (fun v => labels v = none ∧ assigned v ∈ I)

noncomputable def boundaryAssignedOriginalLabels (merge : L → K) (I : Finset K) : Finset L :=
  univ.filter (fun i => merge i ∈ I)

/-- The target of a merged class counts its assigned exceptional vertices
and adds the targets of the original labels in the class. -/
noncomputable def boundaryAssignedTarget (labels : V → Option L) (merge : L → K)
    (assigned : V → K) (target : L → ℕ) (i : K) : ℕ :=
  (boundaryAssignedExceptional labels assigned {i}).card +
    ∑ j ∈ boundaryAssignedOriginalLabels merge {i}, target j

theorem boundaryAssignedTarget_sum (labels : V → Option L) (merge : L → K)
    (assigned : V → K) (target : L → ℕ) (I : Finset K) :
    (∑ i ∈ I, boundaryAssignedTarget labels merge assigned target i) =
      (boundaryAssignedExceptional labels assigned I).card +
        ∑ j ∈ boundaryAssignedOriginalLabels merge I, target j := by
  unfold boundaryAssignedTarget
  rw [sum_add_distrib]
  congr 1
  · let X := (univ : Finset V).filter (fun v => labels v = none)
    have heq (J : Finset K) : boundaryAssignedExceptional labels assigned J =
        X.filter (fun v => assigned v ∈ J) := by
      ext v
      simp [X, boundaryAssignedExceptional]
    simp_rw [heq, mem_singleton]
    exact sum_card_fiberwise_eq_card_filter X I assigned
  · unfold boundaryAssignedOriginalLabels
    simp_rw [mem_singleton]
    exact sum_fiberwise_eq_sum_filter univ I merge target

theorem sum_boundaryAssignedShore {M : Type} [AddCommMonoid M] (labels : V → Option L)
    (merge : L → K) (assigned : V → K) (I : Finset K) (f : V → M)
    (hfixed : ∀ v i, labels v = some i → assigned v = merge i) :
    (∑ v ∈ boundaryAssignedShore assigned I, f v) =
      (∑ v ∈ boundaryAssignedExceptional labels assigned I, f v) +
        ∑ j ∈ boundaryAssignedOriginalLabels merge I,
          ∑ v ∈ univ.filter (fun v => labels v = some j), f v := by
  let J := boundaryAssignedOriginalLabels merge I
  let opt : L ↪ Option L := ⟨some, fun _ _ => Option.some.inj⟩
  let R := (univ : Finset V).filter (fun v => labels v ∈ J.map opt)
  let X := boundaryAssignedExceptional labels assigned I
  have hsum : (∑ j ∈ J, ∑ v ∈ univ.filter (fun v => labels v = some j), f v) = ∑ v ∈ R, f v := by
    have h := sum_fiberwise_eq_sum_filter univ (J.map opt) labels f
    rw [sum_map] at h
    exact h
  change _ = (∑ v ∈ X, f v) + ∑ j ∈ J, _
  rw [hsum]
  have hdisj : Disjoint X R := by
    rw [disjoint_left]
    intro v hx hr
    obtain ⟨j, _, hj⟩ := mem_map.mp (mem_filter.mp hr).2
    exact Option.some_ne_none j (hj.trans (mem_filter.mp hx).2.1)
  rw [← sum_union hdisj]
  apply sum_congr _ (fun _ _ => rfl)
  ext v
  constructor
  · intro hv
    have hvi := (mem_filter.mp hv).2
    cases hl : labels v with
    | none => exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hl, hvi⟩)
    | some j =>
        have hj : j ∈ J := mem_filter.mpr ⟨mem_univ _, (hfixed v j hl) ▸ hvi⟩
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_map.mpr ⟨j, hj, hl.symm⟩⟩)
  · intro hv
    rcases mem_union.mp hv with hx | hr
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
    · obtain ⟨j, hj, hl⟩ := mem_map.mp (mem_filter.mp hr).2
      have hI := (mem_filter.mp hj).2
      rw [← hfixed v j hl.symm] at hI
      exact mem_filter.mpr ⟨mem_univ _, hI⟩

/-- The full real cut has the required parity even when some individual
rows are marked, by adding the original label degrees and saturated degrees. -/
theorem boundaryAssigned_cut_card_mod_two [Fintype E] [DecidableEq V]
    (G : Multigraph V E) (labels : V → Option L) (merge : L → K) (assigned : V → K)
    (target : L → ℕ) (I : Finset K) (q : ℕ)
    (hfixed : ∀ v i, labels v = some i → assigned v = merge i)
    (hfull : ∀ v, labels v = none → G.degree v = q)
    (hrows : ∀ j, (∑ v ∈ univ.filter (fun v => labels v = some j), G.degree v) % 2 =
      (q * target j) % 2) :
    (G.cutEdges (boundaryAssignedShore assigned I)).card % 2 =
      (q * ∑ i ∈ I, boundaryAssignedTarget labels merge assigned target i) % 2 := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
  have hcut := G.sum_degree_eq_twice_inside_add_cut (boundaryAssignedShore assigned I)
  have h := congrArg (fun n : ℕ => (n : ZMod 2)) hcut
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide,
    zero_mul, zero_add] at h
  rw [← h, sum_boundaryAssignedShore labels merge assigned I G.degree hfixed,
    boundaryAssignedTarget_sum labels merge assigned target I]
  have ex : (∑ v ∈ boundaryAssignedExceptional labels assigned I, G.degree v) =
      (boundaryAssignedExceptional labels assigned I).card * q := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v hv => hfull v (mem_filter.mp hv).2.1
  rw [ex, Nat.mul_add, Nat.mul_comm q (boundaryAssignedExceptional labels assigned I).card,
    Nat.cast_add, Nat.cast_add, Finset.mul_sum]
  congr 1
  push_cast
  apply sum_congr rfl
  intro j _
  simpa only [Nat.cast_sum, Nat.cast_mul] using
    (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (hrows j)

omit [Fintype L] in
/-- Discarding copies internal to an assigned class preserves the size and
each endpoint degree of every assigned cut. -/
theorem boundaryAssigned_crossing_cut_identities [Fintype E] [DecidableEq V]
    (G : Multigraph V E) (assigned : V → K) (I : Finset K) :
    let real := (univ : Finset E).filter (fun e => assigned (G.tail e) ≠ assigned (G.head e))
    let S := boundaryAssignedShore assigned I
    ((G.onEdges real).cutEdges S).card = (G.cutEdges S).card ∧
      ∀ v, (G.onEdges real).cutDegree S v = G.cutDegree S v := by
  let real := (univ : Finset E).filter (fun e => assigned (G.tail e) ≠ assigned (G.head e))
  let S := boundaryAssignedShore assigned I
  have sub : G.cutEdges S ⊆ real := by
    intro e he
    obtain h | h := G.mem_cutEdges.mp he
    · refine mem_filter.mpr ⟨mem_univ _, fun eq => h.2 ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, eq ▸ (mem_filter.mp h.1).2⟩
    · refine mem_filter.mpr ⟨mem_univ _, fun eq => h.1 ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, eq.symm ▸ (mem_filter.mp h.2).2⟩
  exact ⟨G.cut_card_restrict real S sub, G.cutDegree_restrict real S sub⟩

section Coloured

variable [DecidableEq V] {G : Multigraph V E} {A : Finset E} {q : ℕ}

theorem ColouringOn.coveredCount_assigned
    (C : G.ColouringOn A q) (c : Fin q) (labels : V → Option L) (merge : L → K)
    (assigned : V → K) (I : Finset K)
    (hfixed : ∀ v i, labels v = some i → assigned v = merge i)
    (hfull : ∀ v, labels v = none → c ∈ C.coloursAt v) :
    C.coveredCount c (boundaryAssignedShore assigned I) =
      (boundaryAssignedExceptional labels assigned I).card +
        ∑ j ∈ boundaryAssignedOriginalLabels merge I,
          C.coveredCount c (univ.filter fun v => labels v = some j) := by
  let J := boundaryAssignedOriginalLabels merge I
  let cover := (univ : Finset V).filter (fun v => c ∈ C.coloursAt v)
  let opt : L ↪ Option L := ⟨some, fun _ _ => Option.some.inj⟩
  let R := cover.filter (fun v => labels v ∈ J.map opt)
  let X := boundaryAssignedExceptional labels assigned I
  have hsum : (∑ j ∈ J, C.coveredCount c (univ.filter fun v => labels v = some j)) = R.card := by
    have h := sum_card_fiberwise_eq_card_filter cover (J.map opt) labels
    rw [sum_map] at h
    rw [← show _ = R.card from h]
    apply sum_congr rfl
    intro j _
    unfold ColouringOn.coveredCount
    congr 1
    ext v
    simp only [cover, opt, mem_filter, mem_univ, true_and]
    exact and_comm
  change _ = X.card + ∑ j ∈ J, _
  rw [hsum]
  have hdisj : Disjoint X R := by
    rw [disjoint_left]
    intro v hx hr
    obtain ⟨j, _, hj⟩ := mem_map.mp (mem_filter.mp hr).2
    have hz := (mem_filter.mp hx).2.1
    exact Option.some_ne_none j (hj.trans hz)
  rw [← card_union_of_disjoint hdisj]
  unfold ColouringOn.coveredCount
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨ha, hc⟩ := mem_filter.mp hv
    have hvi := (mem_filter.mp ha).2
    cases hl : labels v with
    | none => exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hl, hvi⟩)
    | some j =>
        have hj : j ∈ J := mem_filter.mpr ⟨mem_univ _, (hfixed v j hl) ▸ hvi⟩
        exact mem_union_right _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hc⟩, mem_map.mpr ⟨j, hj, hl.symm⟩⟩)
  · intro hv
    rcases mem_union.mp hv with hx | hr
    · obtain ⟨_, hz, hI⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hI⟩, hfull v hz⟩
    · obtain ⟨hc, hmem⟩ := mem_filter.mp hr
      obtain ⟨j, hj, hl⟩ := mem_map.mp hmem
      have hI := (mem_filter.mp hj).2
      rw [← hfixed v j hl.symm] at hI
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hI⟩, (mem_filter.mp hc).2⟩

/-- Each good colour crosses any assigned shore with the parity prescribed by
the sum of that shore's merged targets. -/
theorem ColouringOn.crossingColourCopies_assigned_parity
    (C : G.ColouringOn A q) (c : Fin q) (labels : V → Option L) (merge : L → K)
    (assigned : V → K) (target : L → ℕ) (I : Finset K)
    (hfixed : ∀ v i, labels v = some i → assigned v = merge i)
    (hfull : ∀ v, labels v = none → c ∈ C.coloursAt v)
    (htarget : ∀ j, C.coveredCount c (univ.filter fun v => labels v = some j) % 2 = target j % 2) :
    ((C.crossingColourCopies (boundaryAssignedShore assigned I) c).card : ZMod 2) =
      ∑ i ∈ I, (boundaryAssignedTarget labels merge assigned target i : ZMod 2) := by
  have hc := (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr
    (C.coveredCount_mod_two (boundaryAssignedShore assigned I) c)
  rw [← hc, C.coveredCount_assigned c labels merge assigned I hfixed hfull, ← Nat.cast_sum,
    boundaryAssignedTarget_sum labels merge assigned target I, Nat.cast_add, Nat.cast_add]
  congr 1
  push_cast
  exact sum_congr rfl (fun j _ => (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (htarget j))

end Coloured

#audit_mathlib_axioms boundaryAssignedTarget_sum
#audit_mathlib_axioms boundaryAssigned_cut_card_mod_two
#audit_mathlib_axioms ColouringOn.crossingColourCopies_assigned_parity

end Stiebitz.Multigraph
