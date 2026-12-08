import StiebitzOverfull.PaletteIndexedRequests

/-! Degree accounting after every prefix of the multi-layer repair. The
common buffer has the required degree by conservation over all layers. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteRepair

variable {I V J R : Type} [DecidableEq I] [DecidableEq V] [DecidableEq J]
  [Fintype J] [DecidableEq R]

def endpointChange (start finish : V) (first last : ℤ) (v : V) : ℤ :=
  first * (if start = v then 1 else 0) + last * (if finish = v then 1 else 0)

def bundleDegree (incident : V → Finset I) (count : I → ℤ) (v : V) : ℤ :=
  ∑ e ∈ incident v, count e

omit [DecidableEq I] [DecidableEq V] [DecidableEq R] [Fintype J] in
private theorem factor_at_active {i buffer j : J} (hj : j ≠ buffer) :
    transferFactor i buffer j = if i = j then 1 else 0 := by
  by_cases hi : i = j
  · simp [transferFactor, hi]
  · simp [transferFactor, hi, Ne.symm hi, hj]

omit [DecidableEq I] [DecidableEq V] [DecidableEq J] in
private theorem sum_bundleDegree (incident : V → Finset I) (w : J → I → ℤ) (v : V) :
    (∑ j, bundleDegree incident (w j) v) = ∑ e ∈ incident v, ∑ j, w j e := by
  unfold bundleDegree
  rw [sum_comm]

/-- A family of signed walks with the exact per-layer endpoint requests
repairs all layers, including the buffer. This theorem also records the
legality and per-bundle conservation of every partial execution. -/
theorem replay_repair_degrees
    (requests : Finset R) (incident : V → Finset I) (active : R → J) (buffer : J)
    (start finish : R → V) (first last : R → ℤ)
    (walk : ∀ r, RepairWalk I V incident (start r) (finish r) (first r) (last r))
    (initial lower upper : J → I → ℤ) (wanted : J → V → ℤ)
    (initialBounds : ∀ j e, lower j e ≤ initial j e ∧ initial j e ≤ upper j e)
    (different : ∀ r ∈ requests, active r ≠ buffer)
    (unit : ∀ r ∈ requests, |first r| ≤ 1)
    (disjoint : ∀ r ∈ requests, ∀ r' ∈ requests, r ≠ r' →
      ∀ j < (walk r).stepsBeforeLast + 1, ∀ j' < (walk r').stepsBeforeLast + 1,
        (walk r).bundle j ≠ (walk r').bundle j')
    (supply : ∀ r ∈ requests, ∀ j < (walk r).stepsBeforeLast + 1, ∀ layer,
      let e := (walk r).bundle j
      let value := initial layer e +
        transferFactor (active r) buffer layer * alternatingSign (first r) j
      lower layer e ≤ value ∧ value ≤ upper layer e)
    (wantedTotal : ∀ v, (∑ j, wanted j v) = ∑ j, bundleDegree incident (initial j) v)
    (wantedActive : ∀ j, j ≠ buffer → ∀ v,
      (∑ r ∈ requests.filter (fun r => active r = j), endpointChange (start r) (finish r)
        (first r) (last r) v) = wanted j v - bundleDegree incident (initial j) v) :
    ∃ state : Finset R → J → I → ℤ,
      state ∅ = initial ∧
      (∀ done ⊆ requests, ∀ layer e, lower layer e ≤ state done layer e ∧
        state done layer e ≤ upper layer e ∧ |state done layer e - initial layer e| ≤ 1) ∧
      (∀ done ⊆ requests, ∀ e, (∑ j, state done j e) = ∑ j, initial j e) ∧
      (∀ done ⊆ requests, ∀ layer e,
        (∀ r ∈ done, ∀ j < (walk r).stepsBeforeLast + 1, (walk r).bundle j ≠ e) →
        state done layer e = initial layer e) ∧
      (∀ done ⊆ requests, ∀ r ∈ requests, r ∉ done → ∀ layer e,
        state (insert r done) layer e =
          moveCopies (state done layer) (walk r).bundle
            (transferFactor (active r) buffer layer * first r) (walk r).stepsBeforeLast e) ∧
      ∀ j v, bundleDegree incident (state requests j) v = wanted j v := by
  classical
  obtain ⟨state, empty, limits, unchanged, step, delta⟩ := replay_repair_walks requests incident
    active buffer start finish first last walk initial lower upper initialBounds unit disjoint supply
  have preserve (done : Finset R) (hd : done ⊆ requests) (e : I) :
      (∑ j, state done j e) = ∑ j, initial j e := by
    induction done using Finset.induction_on with
    | empty => rw [empty]
    | insert r done hr ih =>
      have hs : done ⊆ requests := (subset_insert _ _).trans hd
      have hm : r ∈ requests := hd (mem_insert_self _ _)
      simp_rw [step done hs r hm hr, moveCopies, sum_add_distrib, sum_comm (s := univ)]
      rw [ih hs]
      apply add_eq_left.mpr
      apply sum_eq_zero
      intro k _
      by_cases he : (walk r).bundle k = e
      · simp only [if_pos he, alternatingSign_mul]
        rw [← sum_mul, sum_transferFactor _ _ (different r hm), zero_mul]
      · simp [he]
  have activeDone (j : J) (hj : j ≠ buffer) (v : V) :
      bundleDegree incident (state requests j) v = wanted j v := by
    have h := delta requests Subset.rfl j v
    change bundleDegree incident (state requests j) v - bundleDegree incident (initial j) v =
      ∑ r ∈ requests, transferFactor (active r) buffer j * endpointChange (start r) (finish r) (first r) (last r) v at h
    have terms (r : R) : transferFactor (active r) buffer j * endpointChange (start r) (finish r) (first r) (last r) v =
        if active r = j then endpointChange (start r) (finish r) (first r) (last r) v else 0 := by
      rw [factor_at_active hj]
      split_ifs <;> simp
    simp_rw [terms, ← sum_filter] at h
    rw [wantedActive j hj v] at h
    omega
  refine ⟨state, empty, limits, preserve, unchanged, step, fun j v => ?_⟩
  by_cases hj : j = buffer
  · subst j
    have sum := wantedTotal v
    rw [sum_bundleDegree] at sum
    simp_rw [← preserve requests Subset.rfl] at sum
    rw [← sum_bundleDegree] at sum
    rw [← sum_erase_add univ (fun j => wanted j v) (mem_univ buffer),
      ← sum_erase_add univ (fun j => bundleDegree incident (state requests j) v) (mem_univ buffer)] at sum
    have hrest : (∑ j ∈ (univ : Finset J).erase buffer, bundleDegree incident (state requests j) v) =
        ∑ j ∈ (univ : Finset J).erase buffer, wanted j v :=
      sum_congr rfl (fun j hj => activeDone j (mem_erase.mp hj).1 v)
    rw [hrest] at sum
    omega
  · exact activeDone j hj v

#audit_mathlib_axioms replay_repair_degrees

end Stiebitz.PaletteRepair
