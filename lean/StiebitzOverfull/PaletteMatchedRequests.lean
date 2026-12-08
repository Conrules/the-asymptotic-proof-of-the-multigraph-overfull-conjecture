import StiebitzOverfull.PaletteRepairGeometry
import StiebitzOverfull.PalettePathLowerBounds
import StiebitzOverfull.PaletteRepairThreshold
import StiebitzOverfull.PaletteRepairDegrees

/-! Compile the original signed deficits into the complete finite family
of requests handled by the greedy path scheduler. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteRepair

open PalettePathCounting

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

structure MatchedLayerRequests (K : PaletteGeometry V) (g : J → V → ℤ) (buffer : J) where
  size : {j : J // j ≠ buffer} → ℕ
  paired : ∀ j, (Fin (size j) ⊕ Fin (size j)) ≃ Units (g j.val)
  eligible : ∀ j i, let x := paired j (.inl i)
    let y := paired j (.inr i)
    if signedUnit x = signedUnit y then oddPathEndpoints K x.1 y.1 else evenPathEndpoints K x.1 y.1

omit [Fintype J] [DecidableEq J] in
private theorem bipartite_pair_inputs (A : Finset V) (g : V → ℤ)
    (balance : (∑ v ∈ A, g v) = ∑ v ∈ Aᶜ, g v) :
    ∃ n : ℕ, ∃ e : (Fin n ⊕ Fin n) ≃ Units g, ∀ i,
      let x := e (.inl i)
      let y := e (.inr i)
      if signedUnit x = signedUnit y then oddPathEndpoints (.bipartite A) x.1 y.1
        else evenPathEndpoints (.bipartite A) x.1 y.1 := by
  let side (v : V) := decide (v ∈ A)
  have h₁ : (univ : Finset V).filter (fun v => side v = true) = A := by ext v; simp [side]
  have h₂ : (univ : Finset V).filter (fun v => side v = false) = Aᶜ := by ext v; simp [side]
  obtain ⟨n, e, paired⟩ := bipartite_requests g side (by rw [h₁, h₂]; exact balance)
  refine ⟨n, e, fun i => ?_⟩
  let x := e (.inl i)
  let y := e (.inr i)
  change if signedUnit x = signedUnit y then oddPathEndpoints (.bipartite A) x.1 y.1
    else evenPathEndpoints (.bipartite A) x.1 y.1
  by_cases same : signedUnit x = signedUnit y
  · have opp := (paired i).mp same
    have elig : oddPathEndpoints (.bipartite A) x.1 y.1 := by
      change (x.1 ∈ A ∧ y.1 ∉ A) ∨ (y.1 ∈ A ∧ x.1 ∉ A)
      by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A <;> simp_all [side, x, y]
    rw [if_pos same]
    exact elig
  · have eq : side x.1 = side y.1 := by
      by_contra h
      exact same ((paired i).mpr h)
    have elig : evenPathEndpoints (.bipartite A) x.1 y.1 := by
      refine ⟨signedUnit_opposite_vertices x y same, ?_⟩
      change x.1 ∈ A ↔ y.1 ∈ A
      by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A <;> simp_all [side]
    rw [if_neg same]
    exact elig

omit [Fintype J] [DecidableEq J] in
theorem exists_matched_layer_requests (K : PaletteGeometry V) (g : J → V → ℤ) (buffer : J)
    (balanced : ∀ j, j ≠ buffer → BalancedDeficit K (g j)) :
    Nonempty (MatchedLayerRequests K g buffer) := by
  have one (j : {i : J // i ≠ buffer}) : ∃ n : ℕ, ∃ e : (Fin n ⊕ Fin n) ≃ Units (g j.val),
      ∀ i, let x := e (.inl i)
        let y := e (.inr i)
        if signedUnit x = signedUnit y then oddPathEndpoints K x.1 y.1 else evenPathEndpoints K x.1 y.1 := by
    cases K with
    | ordinary =>
      obtain ⟨n, ⟨e⟩⟩ := ordinary_requests (g j.val) (balanced j.val j.property)
      refine ⟨n, e, fun i => ?_⟩
      dsimp only
      split_ifs with h
      · exact Or.inl trivial
      · exact ⟨signedUnit_opposite_vertices _ _ h, trivial⟩
    | bipartite A =>
      exact bipartite_pair_inputs A (g j.val) (balanced j.val j.property)
  choose sizes pairs eligible using one
  exact ⟨⟨sizes, pairs, eligible⟩⟩

namespace MatchedLayerRequests

variable {K : PaletteGeometry V} {g : J → V → ℤ} {buffer : J}
  (Q : MatchedLayerRequests K g buffer)

abbrev Index := Σ j : {j : J // j ≠ buffer}, Fin (Q.size j)

def layer (i : Q.Index) : J := i.1.val
def source (i : Q.Index) : V := (Q.paired i.1 (.inl i.2)).1
def target (i : Q.Index) : V := (Q.paired i.1 (.inr i.2)).1
def first (i : Q.Index) : ℤ := signedUnit (Q.paired i.1 (.inl i.2))
def last (i : Q.Index) : ℤ := signedUnit (Q.paired i.1 (.inr i.2))
def odd (i : Q.Index) : Bool := decide (Q.first i = Q.last i)
def internalCount (L : ℕ) (i : Q.Index) : ℕ := if Q.odd i then L - 1 else L

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem eligible_at (i : Q.Index) :
    if Q.odd i then oddPathEndpoints K (Q.source i) (Q.target i)
    else evenPathEndpoints K (Q.source i) (Q.target i) := by
  have h := Q.eligible i.1 i.2
  change (if Q.first i = Q.last i then oddPathEndpoints K (Q.source i) (Q.target i)
    else evenPathEndpoints K (Q.source i) (Q.target i)) at h
  by_cases hs : Q.first i = Q.last i
  · have hodd : Q.odd i = true := decide_eq_true hs
    rw [if_pos hs] at h
    exact if_pos hodd ▸ h
  · have hodd : ¬ Q.odd i = true := fun he => hs (of_decide_eq_true he)
    rw [if_neg hs] at h
    exact if_neg hodd ▸ h

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem correct_last_sign (L : ℕ) (hL : Odd L) (i : Q.Index) :
    alternatingSign (Q.first i) (Q.internalCount L i) = Q.last i := by
  obtain ⟨m, hm⟩ := hL
  by_cases h : Q.first i = Q.last i
  · have p : (L - 1) % 2 = 0 := by omega
    have hodd : Q.odd i = true := decide_eq_true h
    simp [internalCount, hodd, alternatingSign, p, h]
  · have p : L % 2 ≠ 0 := by omega
    have hodd : Q.odd i = false := decide_eq_false h
    have perm := signedUnit_neg_of_ne (Q.paired i.1 (.inl i.2)) (Q.paired i.1 (.inr i.2)) h
    simpa [internalCount, hodd, alternatingSign, p, first, last] using perm

omit [DecidableEq V] in
theorem count_bound (m h : ℕ) (hV : Fintype.card V ≤ 2 * m)
    (defect : ∀ j v, (g j v).natAbs ≤ h) :
    Fintype.card Q.Index ≤ Fintype.card J * m * h := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have each (j : {j : J // j ≠ buffer}) : Q.size j ≤ m * h := by
    have p := paired_request_bound (Q.paired j) (defect j.val)
    have c := Nat.mul_le_mul_right h hV
    rw [Nat.mul_assoc] at c
    omega
  have s := sum_le_sum (s := (univ : Finset {j : J // j ≠ buffer})) (fun j _ => each j)
  simp only [sum_const, card_univ, nsmul_eq_mul] at s
  calc
    _ ≤ Fintype.card {j : J // j ≠ buffer} * (m * h) := s
    _ ≤ Fintype.card J * (m * h) := Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
    _ = _ := by rw [Nat.mul_assoc]

theorem endpoint_bound (h : ℕ) (defect : ∀ j v, (g j v).natAbs ≤ h) (v : V) :
    (∑ i : Q.Index, endpointLoad (Q.source i) (Q.target i) v) ≤ Fintype.card J * h := by
  rw [Fintype.sum_sigma]
  have each (j : {j : J // j ≠ buffer}) :
      (∑ i : Fin (Q.size j), endpointLoad (Q.source ⟨j, i⟩) (Q.target ⟨j, i⟩) v) ≤ h := by
    have eq : (∑ i : Fin (Q.size j), endpointLoad (Q.source ⟨j, i⟩) (Q.target ⟨j, i⟩) v) =
        ∑ i, ((if (Q.paired j (.inl i)).1 = v then 1 else 0) +
          (if (Q.paired j (.inr i)).1 = v then 1 else 0)) := by
      apply sum_congr rfl
      intro i _
      have same (x : V) :
          @ite ℕ (v = x) (Classical.propDecidable _) 1 0 = if x = v then 1 else 0 := by
        by_cases he : x = v
        · simp [he]
        · simp [he, Ne.symm he]
      exact congrArg₂ Nat.add (same (Q.source ⟨j, i⟩)) (same (Q.target ⟨j, i⟩))
    rw [eq, paired_endpoint_count]
    exact defect j.val v
  have hsum : (∑ _ : {j : J // j ≠ buffer}, h) ≤ Fintype.card J * h := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact Nat.mul_le_mul_right h (Fintype.card_subtype_le (fun j : J => j ≠ buffer))
  exact (sum_le_sum (s := (univ : Finset {j : J // j ≠ buffer})) (fun j _ => each j)).trans hsum

theorem endpoint_balance (j : J) (hj : j ≠ buffer) (v : V) :
    (∑ i ∈ (univ : Finset Q.Index).filter (fun i => Q.layer i = j),
      endpointChange (Q.source i) (Q.target i) (Q.first i) (Q.last i) v) = g j v := by
  rw [sum_filter, Fintype.sum_sigma]
  let j' : {j : J // j ≠ buffer} := ⟨j, hj⟩
  rw [sum_eq_single_of_mem j' (mem_univ _)]
  · have eq : (∑ b : Fin (Q.size j'),
        if Q.layer ⟨j', b⟩ = j then endpointChange (Q.source ⟨j', b⟩) (Q.target ⟨j', b⟩)
          (Q.first ⟨j', b⟩) (Q.last ⟨j', b⟩) v else 0) =
        ∑ b, (signedUnit (Q.paired j' (.inl b)) * (if (Q.paired j' (.inl b)).1 = v then 1 else 0) +
          signedUnit (Q.paired j' (.inr b)) * (if (Q.paired j' (.inr b)).1 = v then 1 else 0)) := by
      apply sum_congr rfl
      intro i _
      have hl : Q.layer ⟨j', i⟩ = j := rfl
      by_cases hu : (Q.paired j' (.inl i)).1 = v <;> by_cases hv : (Q.paired j' (.inr i)).1 = v <;>
        simp [hl, endpointChange, source, target, first, last, hu, hv]
    rw [eq]
    exact paired_endpoint_sum (Q.paired j') v
  · intro a _ ha
    have hn : a.val ≠ j := fun eq => ha (Subtype.ext eq)
    simp [layer, hn]

end MatchedLayerRequests

#audit_mathlib_axioms exists_matched_layer_requests
#audit_mathlib_axioms MatchedLayerRequests.endpoint_balance

end Stiebitz.PaletteRepair
