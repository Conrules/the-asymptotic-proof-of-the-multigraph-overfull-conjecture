import StiebitzOverfull.PaletteRepairReplay

/-! Enumerate the pairs of signed units exactly once and read their
endpoint counts back at individual vertices. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteRepair

/-- Orient the pairs of a finite fixed-point-free involution. Each member
of each pair appears exactly once in the resulting equivalence. -/
theorem Pairing.enumerate {U : Type} [Fintype U] (P : Pairing U) :
    ∃ n : ℕ, ∃ e : (Fin n ⊕ Fin n) ≃ U, ∀ i, P.partner (e (.inl i)) = e (.inr i) := by
  classical
  let rank := Fintype.equivFin U
  let leader (u : U) := rank u < rank (P.partner u)
  have hswap (u : U) : leader (P.partner u) ↔ ¬ leader u := by
    have hne : rank u ≠ rank (P.partner u) := fun h => P.ne u (rank.injective h).symm
    dsimp only [leader]
    rw [P.involutive]
    exact ⟨fun h i => (lt_asymm h i), fun h => lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩
  let A := {u : U // leader u}
  let B := {u : U // ¬ leader u}
  let paired : A ≃ B :=
    ⟨fun u => ⟨P.partner u.val, fun h => (hswap u.val).mp h u.property⟩,
      fun u => ⟨P.partner u.val, (hswap u.val).mpr u.property⟩,
      fun u => Subtype.ext (P.involutive u.val), fun u => Subtype.ext (P.involutive u.val)⟩
  let first := (Fintype.equivFin A).symm
  let e := (Equiv.sumCongr first (first.trans paired)).trans (Equiv.sumCompl leader)
  exact ⟨Fintype.card A, e, fun _ => rfl⟩

variable {V : Type}

def signedUnit {a : V → ℤ} (u : Units a) : ℤ := if Positive a u then 1 else -1

theorem signedUnit_abs {a : V → ℤ} (u : Units a) : |signedUnit u| = 1 := by
  unfold signedUnit
  split_ifs <;> norm_num

theorem signedUnit_eq_iff {a : V → ℤ} (u v : Units a) :
    signedUnit u = signedUnit v ↔ (Positive a u ↔ Positive a v) := by
  by_cases h₁ : Positive a u <;> by_cases h₂ : Positive a v <;> simp [signedUnit, h₁, h₂]

theorem signedUnit_neg_of_ne {a : V → ℤ} (u v : Units a) (h : signedUnit u ≠ signedUnit v) :
    -signedUnit u = signedUnit v := by
  by_cases h₁ : Positive a u <;> by_cases h₂ : Positive a v <;> simp_all [signedUnit]

theorem signedUnit_opposite_vertices {a : V → ℤ} (u v : Units a) (h : signedUnit u ≠ signedUnit v) :
    u.1 ≠ v.1 :=
  opposite_sign_distinct_vertices a (fun hi => h ((signedUnit_eq_iff u v).mpr hi))

variable [Fintype V]

theorem ordinary_requests (a : V → ℤ) (h : Even (∑ v, a v)) :
    ∃ n, Nonempty ((Fin n ⊕ Fin n) ≃ Units a) := by
  obtain ⟨P⟩ := ordinary_pairing a h
  obtain ⟨n, e, _⟩ := P.enumerate
  exact ⟨n, ⟨e⟩⟩

theorem bipartite_requests (a : V → ℤ) (side : V → Bool)
    (h : (∑ v ∈ univ.filter (fun v => side v = true), a v) =
      (∑ v ∈ univ.filter (fun v => side v = false), a v)) :
    ∃ n, ∃ e : (Fin n ⊕ Fin n) ≃ Units a, ∀ i,
      (signedUnit (e (.inl i)) = signedUnit (e (.inr i))) ↔
        side (e (.inl i)).1 ≠ side (e (.inr i)).1 := by
  obtain ⟨P, hp⟩ := bipartite_pairing a side h
  obtain ⟨n, e, he⟩ := P.enumerate
  exact ⟨n, e, fun i => by rw [signedUnit_eq_iff, ← he i]; exact hp _⟩

/-- Exact endpoint count for scheduling, with a double contribution for
a pair whose two signed units are at the same vertex. -/
theorem paired_endpoint_count [DecidableEq V] {a : V → ℤ} {n : ℕ} (e : (Fin n ⊕ Fin n) ≃ Units a) (v : V) :
    (∑ i, ((if (e (.inl i)).1 = v then 1 else 0) +
      (if (e (.inr i)).1 = v then 1 else 0))) = (a v).natAbs := by
  let f (t : Units a) : ℕ := if t.1 = v then 1 else 0
  have h : ∑ t, f t = (a v).natAbs := by
    rw [Fintype.sum_sigma]
    have term (u : V) : (∑ j : Fin (a u).natAbs, f ⟨u, j⟩) =
        if u = v then (a u).natAbs else 0 := by
      by_cases hu : u = v <;> simp [f, hu]
    simp_rw [term]
    simp
  have he := e.sum_comp f
  rw [Fintype.sum_sum_type, h] at he
  simpa only [f, sum_add_distrib] using he

/-- The signed endpoint count recovers the whole requested degree change. -/
theorem paired_endpoint_sum [DecidableEq V] {a : V → ℤ} {n : ℕ} (e : (Fin n ⊕ Fin n) ≃ Units a) (v : V) :
    (∑ i, (signedUnit (e (.inl i)) * (if (e (.inl i)).1 = v then 1 else 0) +
      signedUnit (e (.inr i)) * (if (e (.inr i)).1 = v then 1 else 0))) = a v := by
  let f (t : Units a) : ℤ := signedUnit t * (if t.1 = v then 1 else 0)
  have h : ∑ t, f t = a v := by
    rw [Fintype.sum_sigma]
    have term (u : V) : (∑ j : Fin (a u).natAbs, f ⟨u, j⟩) = if u = v then a v else 0 := by
      by_cases hu : u = v
      · subst u
        by_cases hv : 0 < a v
        · have habs : ((a v).natAbs : ℤ) = a v := Int.natAbs_of_nonneg hv.le
          simp [f, signedUnit, Positive, hv, habs]
        · have habs : ((a v).natAbs : ℤ) = -a v := by
            rw [Int.natCast_natAbs, abs_of_nonpos (le_of_not_gt hv)]
          simp [f, signedUnit, Positive, hv, habs]
      · simp [f, hu]
    simp_rw [term]
    simp
  have he := e.sum_comp f
  rw [Fintype.sum_sum_type, h] at he
  simpa only [f, sum_add_distrib] using he

/-- The number of paired requests is at most half the product of the
vertex count and the maximal absolute deficit. -/
theorem paired_request_bound {a : V → ℤ} {n h : ℕ} (e : (Fin n ⊕ Fin n) ≃ Units a)
    (small : ∀ v, (a v).natAbs ≤ h) : 2 * n ≤ Fintype.card V * h := by
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at hcard
  have hsum : (∑ v, (a v).natAbs) ≤ Fintype.card V * h := by
    simpa using (sum_le_sum (s := (univ : Finset V)) (fun v _ => small v))
  omega

#audit_mathlib_axioms ordinary_requests
#audit_mathlib_axioms bipartite_requests
#audit_mathlib_axioms paired_endpoint_sum

end Stiebitz.PaletteRepair
