import StiebitzOverfull.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity

/-! Incidence counting, odd capacity and the chromatic index. -/

open Finset
open scoped BigOperators
open scoped Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

/-- The odd-cut inequality in the paper's regular theorem. -/
def OddCutsAtLeast (q : ℕ) : Prop :=
  ∀ S : Finset V, Odd S.card → q ≤ (G.cutEdges S).card

theorem sum_degree_eq_twice_inside_add_cut (S : Finset V) :
    ∑ v ∈ S, G.degree v = 2 * (G.insideEdges S).card + (G.cutEdges S).card := by
  classical
  have hdeg (v : V) : G.degree v = ∑ e : E,
      ((if G.tail e = v then 1 else 0) + (if G.head e = v then 1 else 0)) := by
    unfold degree incidentEdges
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v
    · exact (G.loopless e (ht.trans hh.symm)).elim
    · simp [Incides, ht, hh]
    · simp [Incides, ht, hh]
    · simp [Incides, ht, hh]
  simp_rw [hdeg]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
  rw [insideEdges, cutEdges, betweenEdges, Finset.card_filter, Finset.card_filter, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;> simp [ht, hh]

theorem Regular.twice_inside_add_cut {q : ℕ} (h : G.Regular q) (S : Finset V) :
    2 * (G.insideEdges S).card + (G.cutEdges S).card = q * S.card := by
  rw [← G.sum_degree_eq_twice_inside_add_cut S]
  simp_rw [show ∀ v, G.degree v = q from h]
  simp [Nat.mul_comm]

/-- The two equivalent ways to state the inequality on odd shores of a regular graph. -/
theorem Regular.oddCutsAtLeast_iff_oddCapacity {q : ℕ} (h : G.Regular q) :
    G.OddCutsAtLeast q ↔ G.OddCapacity q := by
  constructor <;> intro h' S hS
  all_goals
    have hdouble := h.twice_inside_add_cut G S
    obtain ⟨k, hk⟩ := hS
    have hpos : 0 < S.card := by omega
    have hmul : q * S.card = q * (S.card - 1) + q := by
      conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega]
      simp [Nat.mul_add]
    have hs := h' S ⟨k, hk⟩
    omega

/-- A family of edge copies is a matching if distinct edges have disjoint endpoints. -/
def EdgeMatching (M : Finset E) : Prop :=
  ∀ ⦃e f⦄, e ∈ M → f ∈ M → e ≠ f → ¬ G.AdjacentEdges e f

omit [Fintype V] in
theorem EdgeMatching.two_card_le_of_inside {M : Finset E} {S : Finset V}
    (h : G.EdgeMatching M) (hS : M ⊆ G.insideEdges S) : 2 * M.card ≤ S.card := by
  have htail : Set.InjOn G.tail (M : Set E) := by
    intro e he f hf hef
    by_contra hne
    exact h he hf hne ⟨G.tail e, Or.inl rfl, Or.inl hef.symm⟩
  have hhead : Set.InjOn G.head (M : Set E) := by
    intro e he f hf hef
    by_contra hne
    exact h he hf hne ⟨G.head e, Or.inr rfl, Or.inr hef.symm⟩
  have hd : Disjoint (M.image G.tail) (M.image G.head) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    obtain ⟨e, he, hev⟩ := Finset.mem_image.mp hv
    obtain ⟨f, hf, hfv⟩ := Finset.mem_image.mp hw
    by_cases hef : e = f
    · subst f
      exact G.loopless e (hev.trans hfv.symm)
    · exact h he hf hef ⟨v, Or.inl hev, Or.inr hfv⟩
  have hsub : M.image G.tail ∪ M.image G.head ⊆ S := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact ((Finset.mem_filter.mp (hS he)).2).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact ((Finset.mem_filter.mp (hS he)).2).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn htail,
    Finset.card_image_of_injOn hhead] at hc
  omega

omit [Fintype V] in
theorem ProperColoring.oddCapacity {q : ℕ} {c : E → Fin q} (hc : G.ProperColoring c) :
    G.OddCapacity q := by
  intro S hodd
  obtain ⟨k, hk⟩ := hodd
  let f := fun i : Fin q => (G.insideEdges S).filter (fun e => c e = i)
  have hle (i : Fin q) : (f i).card ≤ k := by
    have hm : G.EdgeMatching (f i) := by
      intro e d he hd hne hadj
      exact hc hne hadj ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hd).2.symm)
    have h := hm.two_card_le_of_inside G (Finset.filter_subset _ _)
    omega
  have hsum : (G.insideEdges S).card = ∑ i : Fin q, (f i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hs : (G.insideEdges S).card ≤ q * k := by
    rw [hsum]
    calc
      _ ≤ ∑ _i : Fin q, k := Finset.sum_le_sum (fun i _ => hle i)
      _ = q * k := by simp
  have heq : q * (S.card - 1) = 2 * (q * k) := by
    rw [show S.card - 1 = 2 * k by omega]
    ac_rfl
  omega

omit [Fintype V] in
theorem EdgeColorable.oddCapacity {q : ℕ} (h : G.EdgeColorable q) : G.OddCapacity q := by
  obtain ⟨c, hc⟩ := h
  exact hc.oddCapacity G

omit [Fintype V] in
/-- Proper colours at a vertex inject its incident edge copies into the palette. -/
theorem ProperColoring.degree_le {q : ℕ} {c : E → Fin q} (hc : G.ProperColoring c) (v : V) :
    G.degree v ≤ q := by
  classical
  have hinj : Set.InjOn c (G.incidentEdges v : Set E) := by
    intro e he f hf hcf
    by_contra hne
    exact hc hne ⟨v, G.mem_incidentEdges.mp he, G.mem_incidentEdges.mp hf⟩ hcf
  have hcard := Finset.card_le_univ ((G.incidentEdges v).image c)
  rw [Finset.card_image_of_injOn hinj, Fintype.card_fin] at hcard
  exact hcard

theorem EdgeColorable.maxDegree_le {q : ℕ} (h : G.EdgeColorable q) : G.maxDegree ≤ q := by
  obtain ⟨c, hc⟩ := h
  exact (G.maxDegree_le_iff q).mpr (hc.degree_le G)

omit [Fintype V] [DecidableEq V] in
theorem edgeColorable_card_edges : G.EdgeColorable (Fintype.card E) := by
  let c := Fintype.equivFin E
  refine ⟨c, ?_⟩
  intro e f hne _ hc
  exact hne (c.injective hc)

/-- The minimum number of colours in a proper colouring of the edge copies. -/
noncomputable def chromaticIndex : ℕ :=
  Nat.find (show ∃ q, G.EdgeColorable q from ⟨_, G.edgeColorable_card_edges⟩)

omit [Fintype V] [DecidableEq V] in
theorem edgeColorable_chromaticIndex : G.EdgeColorable G.chromaticIndex := Nat.find_spec _

omit [Fintype V] [DecidableEq V] in
theorem edgeColorable_iff_chromaticIndex_le {q : ℕ} :
    G.EdgeColorable q ↔ G.chromaticIndex ≤ q := by
  constructor
  · exact Nat.find_min' _
  · exact G.edgeColorable_chromaticIndex.mono G

theorem maxDegree_le_chromaticIndex : G.maxDegree ≤ G.chromaticIndex :=
  G.edgeColorable_chromaticIndex.maxDegree_le G

theorem chromaticIndex_eq_maxDegree_iff :
    G.chromaticIndex = G.maxDegree ↔ G.EdgeColorable G.maxDegree := by
  rw [G.edgeColorable_iff_chromaticIndex_le]
  exact ⟨fun h => h.le, fun h => le_antisymm h G.maxDegree_le_chromaticIndex⟩

/-- The fibres of a proper colouring are perfect matchings exactly when every
    vertex is incident with an edge of each colour. -/
def OneFactorization (q : ℕ) : Prop :=
  ∃ c : E → Fin q, G.ProperColoring c ∧
    ∀ v i, ∃ e, G.Incides v e ∧ c e = i

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem OneFactorization.edgeColorable {q : ℕ} (h : G.OneFactorization q) :
    G.EdgeColorable q := by
  obtain ⟨c, hc, _⟩ := h
  exact ⟨c, hc⟩

omit [Fintype V] in
/-- A proper `q`-colouring of a `q`-regular graph saturates every vertex in each colour. -/
theorem Regular.oneFactorization_iff_edgeColorable {q : ℕ} (h : G.Regular q) :
    G.OneFactorization q ↔ G.EdgeColorable q := by
  refine ⟨fun hf => hf.edgeColorable G, ?_⟩
  rintro ⟨c, hc⟩
  refine ⟨c, hc, fun v i => ?_⟩
  have hinj : Set.InjOn c (G.incidentEdges v : Set E) := by
    intro e he f hf hcf
    by_contra hne
    exact hc hne ⟨v, G.mem_incidentEdges.mp he, G.mem_incidentEdges.mp hf⟩ hcf
  have hcard : ((G.incidentEdges v).image c).card = Fintype.card (Fin q) := by
    rw [Finset.card_image_of_injOn hinj, Fintype.card_fin]
    exact h v
  have heq := Finset.eq_univ_of_card _ hcard
  have hi : i ∈ (G.incidentEdges v).image c := by rw [heq]; exact Finset.mem_univ i
  obtain ⟨e, he, hei⟩ := Finset.mem_image.mp hi
  exact ⟨e, G.mem_incidentEdges.mp he, hei⟩

end Stiebitz.Multigraph
