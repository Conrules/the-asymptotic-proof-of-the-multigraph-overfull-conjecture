import StiebitzOverfull.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E)

omit [Fintype V] [DecidableEq E] in
theorem betweenEdges_singleton_card (v : V) (S : Finset V) :
    (G.betweenEdges {v} S).card = ∑ w ∈ S, G.multiplicity v w := by
  let other (e : E) := if G.tail e = v then G.head e else G.tail e
  have hmem (e : E) (he : e ∈ G.betweenEdges {v} S) : other e ∈ S := by
    rcases G.mem_betweenEdges.mp he with ⟨hv, hs⟩ | ⟨hs, hv⟩
    · simpa [other, mem_singleton.mp hv] using hs
    · have hv' := mem_singleton.mp hv
      have ht : G.tail e ≠ v := fun ht => G.loopless e (ht.trans hv'.symm)
      simpa [other, ht] using hs
  rw [card_eq_sum_card_fiberwise (f := other) hmem]
  apply sum_congr rfl
  intro w hw
  unfold multiplicity
  congr 1
  ext e
  simp only [mem_filter, mem_betweenEdges, mem_singleton, mem_edgesBetween, HasEndpoints]
  by_cases h : G.tail e = v
  · have h' : G.head e ≠ v := fun hv => G.loopless e (h.trans hv.symm)
    simp only [h, h', true_and, and_false, or_false, other, ↓reduceIte]
    exact ⟨And.right, fun he => ⟨he ▸ hw, he⟩⟩
  · simp only [h, false_and, false_or, other, ↓reduceIte]
    constructor
    · rintro ⟨⟨_, hv⟩, hw'⟩
      exact ⟨hw', hv⟩
    · rintro ⟨hw', hv⟩
      exact ⟨⟨hw' ▸ hw, hv⟩, hw'⟩

omit [DecidableEq E] in
theorem degree_eq_sum_multiplicity (v : V) :
    G.degree v = ∑ w : V, G.multiplicity v w := by
  rw [← G.betweenEdges_singleton_card]
  unfold degree
  congr 1
  ext e
  simp [Incides]

omit [DecidableEq E] in
theorem sum_multiplicity_le_of_mem {μ : ℕ} (hμ : G.maxMultiplicity ≤ μ)
    {S : Finset V} {v : V} (hv : v ∈ S) :
    ∑ w ∈ S, G.multiplicity v w ≤ μ * (S.card - 1) := by
  have hz : ∑ w ∈ S.erase v, G.multiplicity v w = ∑ w ∈ S, G.multiplicity v w := by
    simpa only [G.multiplicity_self, add_zero] using
      (sum_erase_add (s := S) (f := G.multiplicity v) hv)
  rw [← hz]
  calc
    _ ≤ ∑ _w ∈ S.erase v, μ :=
      sum_le_sum fun w _ => (G.multiplicity_le_maxMultiplicity v w).trans hμ
    _ = μ * (S.card - 1) := by simp [sum_const, card_erase_of_mem hv, Nat.mul_comm]

omit [Fintype V] [DecidableEq E] in
theorem betweenEdges_card_of_disjoint {A B : Finset V} (hdis : Disjoint A B) :
    (G.betweenEdges A B).card = ∑ v ∈ A, (G.betweenEdges {v} B).card := by
  let side (e : E) := if G.tail e ∈ A then G.tail e else G.head e
  have hmem (e : E) (he : e ∈ G.betweenEdges A B) : side e ∈ A := by
    rcases G.mem_betweenEdges.mp he with ⟨ht, _⟩ | ⟨ht, hh⟩
    · simp [side, ht]
    · have hn : G.tail e ∉ A := fun hs => disjoint_left.mp hdis hs ht
      simp [side, hn, hh]
  rw [card_eq_sum_card_fiberwise (f := side) hmem]
  apply sum_congr rfl
  intro v hv
  congr 1
  ext e
  simp only [mem_filter, mem_betweenEdges, mem_singleton]
  by_cases ht : G.tail e ∈ A
  · have hn : G.tail e ∉ B := fun hb => disjoint_left.mp hdis ht hb
    simp only [ht, true_and, hn, false_and, or_false, side, ↓reduceIte]
    exact and_comm
  · simp only [ht, false_and, false_or, side, ↓reduceIte]
    constructor
    · rintro ⟨⟨hb, _⟩, he⟩
      exact Or.inr ⟨hb, he⟩
    · rintro (⟨he, _⟩ | ⟨hb, he⟩)
      · exact (ht (he.symm ▸ hv)).elim
      · exact ⟨⟨hb, he.symm ▸ hv⟩, he⟩

omit [Fintype V] in
theorem insideEdges_union_card_of_disjoint {A B : Finset V} (hd : Disjoint A B) :
    (G.insideEdges (A ∪ B)).card =
      (G.insideEdges A).card + (G.insideEdges B).card + (G.betweenEdges A B).card := by
  have hdis (v : V) : ¬ (v ∈ A ∧ v ∈ B) := fun h => disjoint_left.mp hd h.1 h.2
  have hunion : G.insideEdges (A ∪ B) =
      G.insideEdges A ∪ G.insideEdges B ∪ G.betweenEdges A B := by
    ext e
    simp only [mem_insideEdges, mem_union, mem_betweenEdges]
    tauto
  rw [hunion, card_union_of_disjoint, card_union_of_disjoint]
  · refine disjoint_left.mpr ?_
    intro e he hB
    simp only [mem_insideEdges] at he hB
    exact hdis _ ⟨he.1, hB.1⟩
  · refine disjoint_left.mpr ?_
    intro e he hAB
    simp only [mem_union, mem_insideEdges, mem_betweenEdges] at he hAB
    have ht := hdis (G.tail e)
    have hh := hdis (G.head e)
    tauto

omit [Fintype V] [DecidableEq E] in
@[simp] theorem insideEdges_singleton (v : V) : G.insideEdges {v} = ∅ := by
  ext e
  simp only [mem_insideEdges, mem_singleton, notMem_empty, iff_false]
  exact fun ⟨ht, hh⟩ => G.loopless e (ht.trans hh.symm)

end Stiebitz.Multigraph
