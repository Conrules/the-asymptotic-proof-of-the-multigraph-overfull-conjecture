import StiebitzOverfull.Counting
import StiebitzOverfull.RegularizationArithmetic
import StiebitzOverfull.RegularizationCounting

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : Multigraph V E)

private theorem odd_compl_of_even_order (he : Even (Fintype.card V)) (S : Finset V)
    (ho : Odd S.card) : Odd (Sᶜ.card) := by
  have h := Finset.card_compl S
  have hle := Finset.card_le_univ S
  obtain ⟨m, hm⟩ := he
  obtain ⟨k, hk⟩ := ho
  exact ⟨m - k - 1, by omega⟩

private theorem small_fresh_shore (T S : Finset V) {t : ℕ}
    (ht : Even t) (hcard : T.card ≤ t + 1) :
    2 * (S ∩ T).card ≤ t ∨ 2 * (Sᶜ ∩ T).card ≤ t := by
  have hdis : Disjoint (S ∩ T) (Sᶜ ∩ T) := by
    refine disjoint_left.mpr ?_
    intro v hv hw
    exact (mem_compl.mp (mem_inter.mp hw).1) (mem_inter.mp hv).1
  have hcover : (S ∩ T) ∪ (Sᶜ ∩ T) = T := by ext v; simp; tauto
  have hcount := card_union_of_disjoint hdis
  rw [hcover] at hcount
  obtain ⟨j, hj⟩ := ht
  omega

omit [DecidableEq E] in
private theorem fresh_cross_lower {q μ c : ℕ} (T S : Finset V) {v : V}
    (hreg : R.Regular q) (hμ : R.maxMultiplicity ≤ μ)
    (hv : v ∈ S ∩ T)
    (hload : (R.betweenEdges {v} Tᶜ).card ≤ c) :
    q - c - μ * ((S ∩ T).card - 1) ≤ (R.betweenEdges {v} (T \ S)).card := by
  let A := S ∩ T
  let B := T \ S
  have hAB : A ∪ B = T := by
    ext w
    simp [A, B]
    tauto
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro w hwa hwb
    exact (mem_sdiff.mp hwb).2 (mem_inter.mp hwa).1
  have hparts : q = (∑ w ∈ A, R.multiplicity v w) +
      (∑ w ∈ B, R.multiplicity v w) + ∑ w ∈ Tᶜ, R.multiplicity v w := by
    rw [← sum_union hdis, hAB, ← sum_union (disjoint_compl_right : Disjoint T Tᶜ),
      union_compl, ← R.degree_eq_sum_multiplicity, hreg v]
  rw [R.betweenEdges_singleton_card] at hload ⊢
  have hsame := R.sum_multiplicity_le_of_mem hμ hv
  change ∑ w ∈ A, R.multiplicity v w ≤ μ * ((S ∩ T).card - 1) at hsame
  change _ ≤ ∑ w ∈ B, R.multiplicity v w
  omega

omit [DecidableEq E] in
private theorem large_fresh_shore {q μ c t : ℕ} (T S : Finset V)
    (hreg : R.Regular q) (hμ : R.maxMultiplicity ≤ μ) (hD : 64 * μ ≤ q)
    (hc : 4 * c ≤ q + 20 * μ) (hsize : 2 ≤ (S ∩ T).card)
    (hhalf : 2 * (S ∩ T).card ≤ t) (ht : μ * t < q + 4 * μ)
    (hload : ∀ v ∈ T, (R.betweenEdges {v} Tᶜ).card ≤ c) :
    q ≤ (R.cutEdges S).card := by
  let A := S ∩ T
  let B := T \ S
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro v hva hvb
    exact (mem_sdiff.mp hvb).2 (mem_inter.mp hva).1
  have hsub : R.betweenEdges A B ⊆ R.cutEdges S := by
    intro e he
    simp only [mem_betweenEdges, A, B, mem_inter, mem_sdiff] at he
    rw [mem_cutEdges]
    tauto
  calc
    q ≤ A.card * (q - c - μ * (A.card - 1)) :=
      Stiebitz.fresh_cut_bound q μ c A.card t hD hc hsize hhalf ht
    _ = ∑ _v ∈ A, (q - c - μ * (A.card - 1)) := by simp
    _ ≤ ∑ v ∈ A, (R.betweenEdges {v} B).card :=
      sum_le_sum fun v hv => R.fresh_cross_lower T S hreg hμ hv (hload v (mem_inter.mp hv).2)
    _ = (R.betweenEdges A B).card := (R.betweenEdges_card_of_disjoint hdis).symm
    _ ≤ _ := card_le_card hsub

private theorem small_fresh_cut {q μ c t : ℕ} (T S : Finset V)
    (hreg : R.Regular q) (hμ : R.maxMultiplicity ≤ μ) (hD : 64 * μ ≤ q)
    (hc : 4 * c ≤ q + 20 * μ) (hhalf : 2 * (S ∩ T).card ≤ t) (ht : μ * t < q + 4 * μ)
    (hload : ∀ w ∈ T, (R.betweenEdges {w} Tᶜ).card ≤ c)
    (hold : ∀ U ⊆ Tᶜ, Odd U.card → 2 * (R.insideEdges U).card ≤ q * (U.card - 1))
    (hslot : ∀ w ∈ T, ∀ U ⊆ Tᶜ, Even U.card →
      2 * (R.insideEdges U).card + 2 * (R.betweenEdges U {w}).card ≤ q * U.card)
    (hodd : Odd S.card) : q ≤ (R.cutEdges S).card := by
  let A := S ∩ T
  let U := S \ T
  have hsplit : U ∪ A = S := by ext v; simp [U, A]; tauto
  have hdis : Disjoint U A := by
    refine disjoint_left.mpr ?_
    intro v hv hw
    exact (mem_sdiff.mp hv).2 (mem_inter.mp hw).2
  have hU : U ⊆ Tᶜ := fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
  have hcut := hreg.twice_inside_add_cut R S
  rcases Nat.lt_or_ge A.card 2 with hA | hA
  · by_cases hA0 : A.card = 0
    · have hAn : A = ∅ := card_eq_zero.mp hA0
      have hUS : U = S := by simpa [hAn] using hsplit
      have hcap := hold U hU (hUS ▸ hodd)
      rw [hUS] at hcap
      obtain ⟨j, hj⟩ := hodd
      have hmul : q * S.card = q * (S.card - 1) + q := by
        conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one]
      omega
    · have hA1 : A.card = 1 := by omega
      obtain ⟨w, hw⟩ := card_eq_one.mp hA1
      have hwT : w ∈ T := by
        apply fun h => (mem_inter.mp h).2
        change w ∈ A
        simp [hw]
      have hcardS := card_union_of_disjoint hdis
      rw [hsplit, hA1] at hcardS
      obtain ⟨j, hj⟩ := hodd
      have hUeven : Even U.card := ⟨j, by omega⟩
      have hcap := hslot w hwT U hU hUeven
      have hinside := R.insideEdges_union_card_of_disjoint hdis
      rw [hsplit, hw, R.insideEdges_singleton, card_empty, add_zero] at hinside
      rw [hcardS, Nat.mul_add, Nat.mul_one] at hcut
      omega
  · exact R.large_fresh_shore T S hreg hμ hD hc hA hhalf ht hload

/-- A completion satisfying the paper's placement constraints has all odd
cuts of size at least `q`.  `T` is the set of new vertices, and `c` bounds
the number of old-to-new edges incident with any one of them.  The input
`hslot` is the even-original-shore placement condition, expressed without
truncated subtraction.  This lemma checks every cut of the actual graph. -/
theorem completion_oddCuts {q μ c t : ℕ} (T : Finset V)
    (hreg : R.Regular q) (hμ : R.maxMultiplicity ≤ μ) (hD : 64 * μ ≤ q)
    (heven : Even R.order) (htEven : Even t) (hTcard : T.card ≤ t + 1)
    (ht : μ * t < q + 4 * μ) (hc : 4 * c ≤ q + 20 * μ)
    (hload : ∀ w ∈ T, (R.betweenEdges {w} Tᶜ).card ≤ c)
    (hold : ∀ U ⊆ Tᶜ, Odd U.card → 2 * (R.insideEdges U).card ≤ q * (U.card - 1))
    (hslot : ∀ w ∈ T, ∀ U ⊆ Tᶜ, Even U.card →
      2 * (R.insideEdges U).card + 2 * (R.betweenEdges U {w}).card ≤ q * U.card) :
    R.OddCutsAtLeast q := by
  intro S hS
  rcases small_fresh_shore T S htEven hTcard with hs | hs
  · exact R.small_fresh_cut T S hreg hμ hD hc hs ht hload hold hslot hS
  · rw [← R.cutEdges_compl S]
    exact R.small_fresh_cut T Sᶜ hreg hμ hD hc hs ht hload hold hslot
      (odd_compl_of_even_order heven S hS)

end Stiebitz.Multigraph
