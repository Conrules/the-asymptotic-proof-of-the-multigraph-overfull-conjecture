import StiebitzOverfull.PaletteAlternatingRepair
import StiebitzOverfull.AxiomAudit

/-! Realize a complete family of signed requests by alternating transfers
on disjoint bundles. Every subfamily describes a legal intermediate state. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteRepair

/-- A positive-length walk with its actual bundle at each step. The two
endpoint changes have the prescribed signs, including a repeated endpoint. -/
structure RepairWalk (I V : Type) [DecidableEq I] (incident : V → Finset I)
    (start finish : V) (first last : ℤ) where
  stepsBeforeLast : ℕ
  vertex : ℕ → V
  bundle : ℕ → I
  start_eq : vertex 0 = start
  finish_eq : vertex (stepsBeforeLast + 1) = finish
  last_eq : alternatingSign first stepsBeforeLast = last
  loopless : ∀ j < stepsBeforeLast + 1, vertex j ≠ vertex (j + 1)
  incidence : ∀ j < stepsBeforeLast + 1, ∀ v,
    bundle j ∈ incident v ↔ vertex j = v ∨ vertex (j + 1) = v
  distinct : Set.InjOn bundle ↑(range (stepsBeforeLast + 1))

variable {I V J R : Type} [DecidableEq I] [DecidableEq V] [DecidableEq J]
  [Fintype J] [DecidableEq R]

theorem alternatingSign_mul (s c : ℤ) (j : ℕ) :
    alternatingSign (c * s) j = c * alternatingSign s j := by
  by_cases h : j % 2 = 0 <;> simp [alternatingSign, h]

/-- A request targets its active layer at one end of the transfer and the
same common buffer at the other end. -/
def transferFactor (active buffer layer : J) : ℤ :=
  if layer = active then 1 else if layer = buffer then -1 else 0

omit [Fintype J] [DecidableEq R] [DecidableEq V] in
theorem RepairWalk.bundle_delta (incident : V → Finset I) {u v : V} {s t : ℤ}
    (W : RepairWalk I V incident u v s t) (active buffer layer : J) (p : I) :
    moveCopies (fun _ => 0) W.bundle (transferFactor active buffer layer * s) W.stepsBeforeLast p =
      transferFactor active buffer layer *
        moveCopies (fun _ => 0) W.bundle s W.stepsBeforeLast p := by
  simp only [moveCopies, zero_add, alternatingSign_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : W.bundle j = p <;> simp [h]

omit [Fintype J] in
/-- Replay all transfers in any order. A partial replay obeys the same
per-layer bounds as an initial allocation or the corresponding legal
single transfer. Each bundle changes at most once across the entire run. -/
theorem replay_repair_walks
    (requests : Finset R) (incident : V → Finset I) (active : R → J) (buffer : J)
    (start finish : R → V) (first last : R → ℤ)
    (walk : ∀ r, RepairWalk I V incident (start r) (finish r) (first r) (last r))
    (initial lower upper : J → I → ℤ)
    (initialBounds : ∀ j e, lower j e ≤ initial j e ∧ initial j e ≤ upper j e)
    (unit : ∀ r ∈ requests, |first r| ≤ 1)
    (disjoint : ∀ r ∈ requests, ∀ r' ∈ requests, r ≠ r' →
      ∀ j < (walk r).stepsBeforeLast + 1, ∀ j' < (walk r').stepsBeforeLast + 1,
        (walk r).bundle j ≠ (walk r').bundle j')
    (supply : ∀ r ∈ requests, ∀ j < (walk r).stepsBeforeLast + 1, ∀ layer,
      let e := (walk r).bundle j
      let value := initial layer e +
        transferFactor (active r) buffer layer * alternatingSign (first r) j
      lower layer e ≤ value ∧ value ≤ upper layer e) :
    ∃ state : Finset R → J → I → ℤ,
      state ∅ = initial ∧
      (∀ done ⊆ requests, ∀ layer e, lower layer e ≤ state done layer e ∧
        state done layer e ≤ upper layer e ∧ |state done layer e - initial layer e| ≤ 1) ∧
      (∀ done ⊆ requests, ∀ layer e,
        (∀ r ∈ done, ∀ j < (walk r).stepsBeforeLast + 1, (walk r).bundle j ≠ e) →
        state done layer e = initial layer e) ∧
      (∀ done ⊆ requests, ∀ r ∈ requests, r ∉ done → ∀ layer e,
        state (insert r done) layer e =
          moveCopies (state done layer) (walk r).bundle
            (transferFactor (active r) buffer layer * first r) (walk r).stepsBeforeLast e) ∧
      ∀ done ⊆ requests, ∀ layer v,
        (∑ e ∈ incident v, state done layer e) - ∑ e ∈ incident v, initial layer e =
          ∑ r ∈ done, transferFactor (active r) buffer layer *
            (first r * (if start r = v then 1 else 0) + last r * (if finish r = v then 1 else 0)) := by
  classical
  let delta (r : R) (layer : J) (e : I) := moveCopies (fun _ => 0) (walk r).bundle
    (transferFactor (active r) buffer layer * first r) (walk r).stepsBeforeLast e
  let state (done : Finset R) (layer : J) (e : I) := initial layer e + ∑ r ∈ done, delta r layer e
  have noDelta {r : R} {layer : J} {e : I}
      (h : ∀ j < (walk r).stepsBeforeLast + 1, (walk r).bundle j ≠ e) : delta r layer e = 0 :=
    moveCopies_of_not_used _ _ _ _ _ h
  have onlyDelta {r : R} {layer : J} {j : ℕ} (hj : j < (walk r).stepsBeforeLast + 1) :
      delta r layer ((walk r).bundle j) =
        transferFactor (active r) buffer layer * alternatingSign (first r) j := by
    dsimp only [delta]
    rw [moveCopies_of_used _ _ _ _ _ hj (walk r).distinct, zero_add, alternatingSign_mul]
  refine ⟨state, by funext layer e; simp [state], ?_, ?_, ?_, ?_⟩
  · intro done hdone layer e
    by_cases used : ∃ r ∈ done, ∃ j < (walk r).stepsBeforeLast + 1, (walk r).bundle j = e
    · obtain ⟨r, hr, j, hj, rfl⟩ := used
      have hz : state done layer ((walk r).bundle j) =
          initial layer ((walk r).bundle j) +
            transferFactor (active r) buffer layer * alternatingSign (first r) j := by
        dsimp only [state]
        rw [sum_eq_single_of_mem r hr, onlyDelta hj]
        intro r' hr' ne
        exact noDelta (fun j' hj' => disjoint r' (hdone hr') r (hdone hr) ne j' hj' j hj)
      rw [hz]
      refine ⟨(supply r (hdone hr) j hj layer).1, (supply r (hdone hr) j hj layer).2, ?_⟩
      rw [add_sub_cancel_left, abs_mul]
      have ha : |alternatingSign (first r) j| ≤ 1 := by
        by_cases hj : j % 2 = 0 <;> simpa [alternatingSign, hj] using unit r (hdone hr)
      have hf : |transferFactor (active r) buffer layer| ≤ 1 := by
        unfold transferFactor
        split_ifs <;> norm_num
      exact (mul_le_mul hf ha (abs_nonneg _) (by decide : (0 : ℤ) ≤ 1)).trans (by decide)
    · have hsum : (∑ r ∈ done, delta r layer e) = 0 := by
        apply sum_eq_zero
        intro r hr
        exact noDelta (fun j hj he => used ⟨r, hr, j, hj, he⟩)
      simp only [state, hsum, add_zero, sub_self, abs_zero]
      exact ⟨(initialBounds layer e).1, (initialBounds layer e).2, by decide⟩
  · intro done _ layer e h
    dsimp only [state]
    rw [sum_eq_zero (fun r hr => noDelta (h r hr)), add_zero]
  · intro done _ r _ fresh layer e
    rw [show state (insert r done) layer e = initial layer e + ∑ x ∈ insert r done, delta x layer e from rfl,
      sum_insert fresh]
    simp only [state, delta, moveCopies, zero_add]
    ring
  · intro done _ layer v
    simp only [state, sum_add_distrib, add_sub_cancel_left]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp_rw [delta, (walk r).bundle_delta incident (active r) buffer layer, ← mul_sum]
    congr 1
    have h := moveCopies_degree_difference (fun (_ : I) => 0) (walk r).bundle (walk r).vertex incident
      (first r) (walk r).stepsBeforeLast (walk r).loopless (walk r).incidence v
    simpa only [sum_const_zero, sub_zero, (walk r).start_eq, (walk r).finish_eq, (walk r).last_eq] using h

omit [DecidableEq R] [DecidableEq V] [DecidableEq I] in
theorem sum_transferFactor (active buffer : J) (h : active ≠ buffer) :
    (∑ j, transferFactor active buffer j) = 0 := by
  have term (j : J) : transferFactor active buffer j =
      (if j = active then 1 else 0) + (if j = buffer then -1 else 0) := by
    by_cases ha : j = active
    · subst j; simp [transferFactor, h]
    · simp [transferFactor, ha]
  simp_rw [term, sum_add_distrib]
  simp

#audit_mathlib_axioms replay_repair_walks

end Stiebitz.PaletteRepair
