import StiebitzOverfull.RegularBipartiteArithmetic

/-! Balancing a single ordinary or bipartite block at the end of §3. -/

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators Classical
open BalancePartition

variable {V E : Type} [Fintype V] [DecidableEq V]
  {G : Multigraph V E} {A : Finset E} {q : ℕ}

theorem ColouringOn.coveredCount_parity_eq_card_of_saturated_compl
    (C : G.ColouringOn A q) (S : Finset V) (heven : Even G.order)
    (hs : ∀ v ∉ S, ∀ i : Fin q, i ∈ C.coloursAt v) (i : Fin q) :
    C.coveredCount i S % 2 = S.card % 2 := by
  obtain ⟨t, ht⟩ := C.even_card_missing_inside i S heven (fun v hv => hs v hv i)
  have h := Finset.card_filter_add_card_filter_not
    (s := S) (p := fun v => i ∈ C.coloursAt v)
  unfold ColouringOn.coveredCount
  omega

/-- With one unsigned block the size spread is at most one. -/
theorem ColouringOn.balance_one_plain (balance : ColourClassBalancing)
    (C : G.ColouringOn A q) (S : Finset V)
    (hs : ∀ v ∉ S, ∀ i : Fin q, i ∈ C.coloursAt v) :
    ∃ D : G.ColouringOn A q, (∀ v ∉ S, ∀ i : Fin q, i ∈ D.coloursAt v) ∧
      ∀ a b, D.edgeCount a ≤ D.edgeCount b + 1 := by
  let part : V → Option ((Fin 0 × Bool) ⊕ Fin 1) :=
    fun v => if v ∈ S then some (.inr 0) else none
  have hpart (v : V) : part v = none ↔ v ∉ S := by by_cases hv : v ∈ S <;> simp [part, hv]
  have hplain (j : Fin 1) : plainBlock part j = S := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    ext v
    by_cases hv : v ∈ S <;> simp [plainBlock, part, hv]
  obtain ⟨D, hsat, _, _, _, hsize⟩ := balance C part (fun i => i.elim0)
    (fun v hv => hs v ((hpart v).mp hv)) (fun i => i.elim0)
    (fun j a b => by rw [hplain]; exact C.coveredCount_parity_of_saturated_compl S hs a b)
    (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨D, fun v hv => hsat v ((hpart v).mpr hv), by simpa only [Nat.mul_zero, Nat.zero_add] using hsize⟩

/-- With one signed block the size spread is at most two, and the
coverage difference equals the difference between the sizes of the sides. -/
theorem ColouringOn.balance_one_signed (balance : ColourClassBalancing)
    (C : G.ColouringOn A q) (L R : Finset V) (hdis : Disjoint L R)
    (hs : ∀ v ∉ L ∪ R, ∀ i : Fin q, i ∈ C.coloursAt v)
    (hpar : ∀ i, C.coveredCount i (L ∪ R) % 2 = (L ∪ R).card % 2)
    (hmean : ∑ a, ((C.coveredCount a L : ℤ) - C.coveredCount a R) =
      (q : ℤ) * ((L.card : ℤ) - R.card)) :
    ∃ D : G.ColouringOn A q, (∀ v ∉ L ∪ R, ∀ i : Fin q, i ∈ D.coloursAt v) ∧
      (∀ a, (D.coveredCount a L : ℤ) - D.coveredCount a R = (L.card : ℤ) - R.card) ∧
      ∀ a b, D.edgeCount a ≤ D.edgeCount b + 2 := by
  let part : V → Option ((Fin 1 × Bool) ⊕ Fin 0) :=
    fun v => if v ∈ L then some (.inl (0, true)) else if v ∈ R then some (.inl (0, false)) else none
  have hnone (v : V) : part v = none ↔ v ∉ L ∪ R := by
    by_cases hl : v ∈ L <;> by_cases hr : v ∈ R <;> simp [part, hl, hr]
  have hsideL (j : Fin 1) : signedSide part j true = L := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    ext v
    by_cases hl : v ∈ L
    · simp [signedSide, part, hl]
    · simp only [signedSide, part, hl, if_false, mem_filter, mem_univ, true_and, iff_false]
      split <;> simp
  have hsideR (j : Fin 1) : signedSide part j false = R := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    ext v
    by_cases hl : v ∈ L
    · have hr : v ∉ R := fun hr => Finset.disjoint_left.mp hdis hl hr
      simp [signedSide, part, hl, hr]
    · by_cases hr : v ∈ R <;> simp [signedSide, part, hl, hr]
  have hblock (j : Fin 1) : signedBlock part j = L ∪ R := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    ext v
    by_cases hl : v ∈ L <;> by_cases hr : v ∈ R <;> simp [signedBlock, part, hl, hr]
  obtain ⟨D, hsat, _, _, hbalanced, hsize⟩ := balance C part (fun _ => (L.card : ℤ) - R.card)
    (fun v hv => hs v ((hnone v).mp hv))
    (fun j a b => by rw [hblock]; exact (hpar a).trans (hpar b).symm)
    (fun j => j.elim0)
    (fun j a => by rw [hsideL, hsideR]; exact C.coveredDifference_even a hdis (hpar a))
    (fun j => by simpa only [hsideL, hsideR] using hmean)
  exact ⟨D, fun v hv => hsat v ((hnone v).mpr hv), fun a => by simpa only [hsideL, hsideR] using hbalanced 0 a,
    by simpa only [Nat.mul_one, Nat.add_zero] using hsize⟩

end Stiebitz.Multigraph
