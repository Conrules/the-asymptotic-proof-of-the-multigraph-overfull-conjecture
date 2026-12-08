import StiebitzOverfull.RegularizationArithmetic
import StiebitzOverfull.RegularizationAugment

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Multigraph V E)

theorem TightOdd.exists_maximal_superset {q : ℕ} {A : Finset V} (hA : G.TightOdd q A) :
    ∃ B : Finset V, A ⊆ B ∧ G.MaximalTightOdd q B := by
  classical
  let P (n : ℕ) := ∃ B : Finset V, n = B.card ∧ A ⊆ B ∧ G.TightOdd q B
  have hP : P A.card := ⟨A, rfl, Subset.rfl, hA⟩
  obtain ⟨B, hB, hAB, ht⟩ := Nat.findGreatest_spec (Finset.card_le_univ A) hP
  refine ⟨B, hAB, ht, ?_⟩
  intro C hBC hC
  apply Finset.eq_of_subset_of_card_le hBC
  rw [← hB]
  exact Nat.le_findGreatest (Finset.card_le_univ C) (show P C.card from ⟨C, rfl, hAB.trans hBC, hC⟩)

theorem exists_maximalTightOdd_mem (q : ℕ) (v : V) :
    ∃ A : Finset V, v ∈ A ∧ G.MaximalTightOdd q A := by
  have h : G.TightOdd q {v} := ⟨by simp, G.slack_singleton q v⟩
  obtain ⟨A, hA, ht⟩ := h.exists_maximal_superset G
  exact ⟨A, hA (mem_singleton_self _), ht⟩

/-- Tight odd sets remain tight when subtracting other maximal tight sets,
as long as a witness vertex in the retained shore avoids every subtraction. -/
theorem TightOdd.sdiff_biUnion_of_witness {q : ℕ} (hoc : G.OddCapacity q)
    (hd : G.maxDegree ≤ q) {A : Finset V} (hA : G.TightOdd q A)
    (F : Finset (Finset V)) (hF : ∀ B ∈ F, G.MaximalTightOdd q B)
    {v : V} (hv : v ∈ A) (hvF : ∀ B ∈ F, v ∉ B) : G.TightOdd q (A \ F.biUnion id) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hA
  | @insert B F hnot ih =>
    have hF' : ∀ C ∈ F, G.MaximalTightOdd q C := fun C hc => hF C (mem_insert_of_mem hc)
    have hvF' : ∀ C ∈ F, v ∉ C := fun C hc => hvF C (mem_insert_of_mem hc)
    let T := A \ F.biUnion id
    have hT : G.TightOdd q T := ih hF' hvF'
    have hvT : v ∈ T := by
      apply mem_sdiff.mpr
      exact ⟨hv, fun he => by
        obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp he
        exact hvF' C hC hvC⟩
    have hB := hF B (mem_insert_self _ _)
    have hev : Even (T ∩ B).card := by
      by_contra hn
      have ht := G.tightOdd_union_of_odd_inter hoc hT hB.1 (Nat.not_even_iff_odd.mp hn)
      have hEq := hB.2 subset_union_right ht
      have hvB : v ∈ B := hEq ▸ mem_union_left B hvT
      exact hvF B (mem_insert_self _ _) hvB
    have ht := (G.tightOdd_differences_of_even_inter hoc hd hT hB.1 hev).1
    convert ht using 1
    ext x
    simp only [T, biUnion_insert, mem_sdiff, mem_union, id_eq]
    tauto

omit [Fintype V] in
theorem sum_incident_inside_eq_twice_card (S : Finset V) :
    ∑ v ∈ S, (G.betweenEdges {v} S).card = 2 * (G.insideEdges S).card := by
  classical
  have hUnion (v : V) (hv : v ∈ S) :
      G.betweenEdges {v} S = (G.insideEdges S).filter (fun e => G.tail e = v) ∪
        (G.insideEdges S).filter (fun e => G.head e = v) := by
    ext e
    simp only [mem_betweenEdges, mem_singleton, mem_union, mem_filter, mem_insideEdges]
    constructor
    · rintro (⟨ht, hh⟩ | ⟨ht, hh⟩)
      · exact Or.inl ⟨⟨ht ▸ hv, hh⟩, ht⟩
      · exact Or.inr ⟨⟨ht, hh ▸ hv⟩, hh⟩
    · rintro (⟨⟨_, hh⟩, ht⟩ | ⟨⟨ht, _⟩, hh⟩)
      · exact Or.inl ⟨ht, hh⟩
      · exact Or.inr ⟨ht, hh⟩
  have hdis (v : V) : Disjoint ((G.insideEdges S).filter (fun e => G.tail e = v))
      ((G.insideEdges S).filter (fun e => G.head e = v)) := by
    refine disjoint_left.mpr ?_
    intro e ht hh
    exact G.loopless e ((mem_filter.mp ht).2.trans (mem_filter.mp hh).2.symm)
  calc
    _ = ∑ v ∈ S, (((G.insideEdges S).filter (fun e => G.tail e = v)).card +
      ((G.insideEdges S).filter (fun e => G.head e = v)).card) := by
      apply sum_congr rfl
      intro v hv
      rw [hUnion v hv, card_union_of_disjoint (hdis v)]
    _ = 2 * (G.insideEdges S).card := by
      rw [sum_add_distrib,
        ← card_eq_sum_card_fiberwise (fun _ he => (G.mem_insideEdges.mp he).1),
        ← card_eq_sum_card_fiberwise (fun _ he => (G.mem_insideEdges.mp he).2)]
      omega

theorem twice_inside_le_multiplicity_bound {μ : ℕ} (hμ : G.maxMultiplicity ≤ μ) (S : Finset V) :
    2 * (G.insideEdges S).card ≤ μ * S.card * (S.card - 1) := by
  rw [← G.sum_incident_inside_eq_twice_card S]
  calc
    _ ≤ ∑ _v ∈ S, μ * (S.card - 1) := by
      apply sum_le_sum
      intro v hv
      rw [G.betweenEdges_singleton_card]
      exact G.sum_multiplicity_le_of_mem hμ hv
    _ = _ := by simp only [sum_const, Nat.nsmul_eq_mul]; ring

theorem TightOdd.le_scaled_card {q μ : ℕ} {S : Finset V} (h : G.TightOdd q S)
    (hμ : G.maxMultiplicity ≤ μ) (hcard : 2 ≤ S.card) : q ≤ μ * S.card := by
  have hcap := h.2
  unfold slack at hcap
  have hmul : q * (S.card - 1) + q = q * S.card := by
    conv_rhs => rw [show S.card = (S.card - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have he : q * (S.card - 1) = 2 * (G.insideEdges S).card := by
    zify at hmul ⊢
    linarith
  exact Nat.le_of_mul_le_mul_right (he.trans_le (G.twice_inside_le_multiplicity_bound hμ S))
    (by omega)

noncomputable def maximalTightShores (q : ℕ) : Finset (Finset V) := by
  classical exact univ.filter (G.MaximalTightOdd q)

omit [Fintype V] in
def positiveGroup (q : ℕ) (A : Finset V) : Finset V :=
  A.filter (fun v => G.degree v < q)

omit [Fintype V] in
def totalDeficit (q : ℕ) (A : Finset V) : ℕ := ∑ v ∈ A, (q - G.degree v)

private theorem totalDeficit_cast {q : ℕ} (hd : G.maxDegree ≤ q) (A : Finset V) :
    (G.totalDeficit q A : ℤ) = G.deficit q A := by
  rw [totalDeficit, deficit, Nat.cast_sum]
  apply sum_congr rfl
  intro v _
  rw [Nat.cast_sub ((G.degree_le_maxDegree v).trans hd)]

omit [Fintype V] in
private theorem totalDeficit_positiveGroup (q : ℕ) (A : Finset V) :
    G.totalDeficit q (G.positiveGroup q A) = G.totalDeficit q A := by
  unfold totalDeficit positiveGroup
  rw [sum_filter]
  apply sum_congr rfl
  intro v _
  split_ifs with hv
  · rfl
  · exact (Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hv)).symm

@[simp] theorem mem_maximalTightShores {q : ℕ} {A : Finset V} :
    A ∈ G.maximalTightShores q ↔ G.MaximalTightOdd q A := by simp [maximalTightShores]

omit [Fintype V] in
@[simp] theorem mem_positiveGroup {q : ℕ} {A : Finset V} {v : V} :
    v ∈ G.positiveGroup q A ↔ v ∈ A ∧ G.degree v < q := by simp [positiveGroup]

private theorem positiveGroups_disjoint {q : ℕ} (hc : G.OddCapacity q) (hd : G.maxDegree ≤ q) :
    ((G.maximalTightShores q : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      (G.positiveGroup q) := by
  intro A ha B hb hne
  refine disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨hvA, hdeg⟩ := G.mem_positiveGroup.mp hv
  have hvB := (G.mem_positiveGroup.mp hw).1
  have heq := G.maximalTightOdd_degree_eq_of_inter hc hd (G.mem_maximalTightShores.mp ha)
    (G.mem_maximalTightShores.mp hb) hne (mem_inter.mpr ⟨hvA, hvB⟩)
  omega

private theorem positiveGroups_cover (q : ℕ) :
    (G.maximalTightShores q).biUnion (G.positiveGroup q) = G.positiveGroup q univ := by
  ext v
  simp only [mem_biUnion, mem_maximalTightShores, mem_positiveGroup, mem_univ, true_and]
  constructor
  · rintro ⟨_, _, _, hv⟩
    exact hv
  · intro hv
    obtain ⟨A, ha, ht⟩ := G.exists_maximalTightOdd_mem q v
    exact ⟨A, ht, ha, hv⟩

private theorem positiveGroups_saturate_between {q μ : ℕ} (hf : G.FeasibleAugmentation q μ)
    (hmax : G.MaximallyAugmented q μ) {A B : Finset V} (hA : G.MaximalTightOdd q A)
    (hB : G.MaximalTightOdd q B) (hne : A ≠ B) {u v : V}
    (hu : u ∈ G.positiveGroup q A) (hv : v ∈ G.positiveGroup q B) : G.multiplicity u v = μ := by
  have huniq {C D : Finset V} (hC : G.MaximalTightOdd q C) (hD : G.MaximalTightOdd q D)
      {w : V} (hc : w ∈ C) (hd : w ∈ D) (hw : G.degree w < q) : C = D := by
    by_contra hn
    have heq := G.maximalTightOdd_degree_eq_of_inter hf.2.2 hf.1 hC hD hn
      (mem_inter.mpr ⟨hc, hd⟩)
    omega
  obtain ⟨huA, huq⟩ := G.mem_positiveGroup.mp hu
  obtain ⟨hvB, hvq⟩ := G.mem_positiveGroup.mp hv
  have huv : u ≠ v := by intro he; subst v; exact hne (huniq hA hB huA hvB huq)
  apply hmax.multiplicity_eq G hf huv huq hvq
  rintro S ht ⟨huS, hvS⟩
  obtain ⟨T, hST, hT⟩ := ht.exists_maximal_superset G
  exact hne ((huniq hA hT huA (hST huS) huq).trans (huniq hB hT hvB (hST hvS) hvq).symm)

private noncomputable def trimmedShore (q : ℕ) (A : Finset V) : Finset V :=
  A \ (((G.maximalTightShores q).erase A).biUnion id)

private theorem positiveGroup_subset_trimmedShore {q : ℕ} (hc : G.OddCapacity q)
    (hd : G.maxDegree ≤ q) {A : Finset V} (hA : G.MaximalTightOdd q A) :
    G.positiveGroup q A ⊆ G.trimmedShore q A := by
  intro v hv
  obtain ⟨hvA, hdeg⟩ := G.mem_positiveGroup.mp hv
  refine mem_sdiff.mpr ⟨hvA, ?_⟩
  intro hw
  obtain ⟨B, hb, hvB⟩ := mem_biUnion.mp hw
  obtain ⟨hneq, hB⟩ := mem_erase.mp hb
  have heq := G.maximalTightOdd_degree_eq_of_inter hc hd hA (G.mem_maximalTightShores.mp hB)
    hneq.symm (mem_inter.mpr ⟨hvA, hvB⟩)
  omega

private theorem trimmedShore_tight {q : ℕ} (hc : G.OddCapacity q) (hd : G.maxDegree ≤ q)
    {A : Finset V} (hA : G.MaximalTightOdd q A) (hn : (G.positiveGroup q A).Nonempty) :
    G.TightOdd q (G.trimmedShore q A) := by
  obtain ⟨v, hv⟩ := hn
  have hv' := mem_sdiff.mp (G.positiveGroup_subset_trimmedShore hc hd hA hv)
  exact hA.1.sdiff_biUnion_of_witness G hc hd _
    (fun _ hB => G.mem_maximalTightShores.mp (mem_erase.mp hB).2) hv'.1
    (fun B hB hV => hv'.2 (mem_biUnion.mpr ⟨B, hB, hV⟩))

private theorem trimmedShore_pairwiseDisjoint (q : ℕ) :
    ((G.maximalTightShores q : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      (G.trimmedShore q) := by
  intro A _ B hB hne
  refine disjoint_left.mpr ?_
  intro v hv hw
  exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨B, mem_erase.mpr ⟨hne.symm, hB⟩, (mem_sdiff.mp hw).1⟩)

private theorem large_groups_card_le_four {q μ : ℕ} (hf : G.FeasibleAugmentation q μ)
    (hn : μ * G.order ≤ 4 * q) (hq : 0 < q) :
    ((G.maximalTightShores q).filter (fun A => 2 ≤ (G.positiveGroup q A).card)).card ≤ 4 := by
  classical
  let M := (G.maximalTightShores q).filter (fun A => 2 ≤ (G.positiveGroup q A).card)
  have hpair : (M : Set (Finset V)).PairwiseDisjoint (G.trimmedShore q) := by
    intro A ha B hb hn
    exact G.trimmedShore_pairwiseDisjoint q (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn
  have hbound (A : Finset V) (hA : A ∈ M) : q ≤ μ * (G.trimmedShore q A).card := by
    obtain ⟨ha, hc⟩ := mem_filter.mp hA
    have hh := G.mem_maximalTightShores.mp ha
    have ht := G.trimmedShore_tight hf.2.2 hf.1 hh (card_pos.mp (by omega))
    have hle := card_le_card (G.positiveGroup_subset_trimmedShore hf.2.2 hf.1 hh)
    exact ht.le_scaled_card G hf.2.1 (hc.trans hle)
  have hsum : q * M.card ≤ μ * (M.biUnion (G.trimmedShore q)).card := by
    rw [card_biUnion hpair, Finset.mul_sum]
    calc
      _ = ∑ _A ∈ M, q := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum hbound
  have htotal : q * M.card ≤ q * 4 := by
    exact (hsum.trans ((Nat.mul_le_mul_left _ (card_le_univ _)).trans hn)).trans_eq (Nat.mul_comm _ _)
  exact Nat.le_of_mul_le_mul_left htotal hq

private theorem singleton_clusters_deficit_bound {q μ : ℕ} {B : Finset V}
    (hdeg : G.maxDegree ≤ q) (hm : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.multiplicity u v = μ) :
    G.totalDeficit q B + μ * B.card * B.card ≤ B.card * (q + μ) := by
  have hupper (v : V) (hv : v ∈ B) : μ * (B.card - 1) ≤ G.degree v := by
    have hforce : μ * (B.card - 1) = ∑ w ∈ B.erase v, G.multiplicity v w := by
      calc
        _ = ∑ _w ∈ B.erase v, μ := by simp [card_erase_of_mem hv, Nat.mul_comm]
        _ = _ := by
          apply sum_congr rfl
          intro w hw
          obtain ⟨hne, hw'⟩ := mem_erase.mp hw
          exact (hm v hv w hw' hne.symm).symm
    exact hforce.trans_le (by
      rw [G.degree_eq_sum_multiplicity]
      exact sum_le_sum_of_subset (subset_univ _))
  have hsum : B.card * (μ * (B.card - 1)) ≤ ∑ v ∈ B, G.degree v := by
    calc
      _ = ∑ _v ∈ B, μ * (B.card - 1) := by simp
      _ ≤ _ := sum_le_sum hupper
  have hadd : G.totalDeficit q B + ∑ v ∈ B, G.degree v = B.card * q := by
    unfold totalDeficit
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ B, q := by
        apply sum_congr rfl
        intro v _
        exact Nat.sub_add_cancel ((G.degree_le_maxDegree v).trans hdeg)
      _ = _ := by simp
  by_cases hBc : B.card = 0
  · have hB : B = ∅ := card_eq_zero.mp hBc
    simp [hB, totalDeficit]
  · have hpos : 1 ≤ B.card := by omega
    have hgr : μ * B.card * B.card = B.card * (μ * (B.card - 1)) + B.card * μ := by
      conv_lhs => congr; rfl; rw [show B.card = B.card - 1 + 1 by omega]
      ring
    rw [hgr, Nat.mul_add]
    omega

/-- The deficit bound in the first step of the completion proof, after
maximal feasible augmentation. Multiplication by `4 μ` clears the
denominators in the paper's bound. -/
theorem maximalAugmentation_scaled_totalDeficit {q μ : ℕ} (hf : G.FeasibleAugmentation q μ)
    (hmax : G.MaximallyAugmented q μ) (hn : μ * G.order ≤ 4 * q) (hq : 0 < q) :
    4 * μ * G.totalDeficit q univ ≤ q * q + 18 * μ * q + μ * μ := by
  classical
  let M := G.maximalTightShores q
  let p (A : Finset V) := 2 ≤ (G.positiveGroup q A).card
  let L := M.filter p
  let S := M.filter (fun A => ¬ p A)
  let B := S.biUnion (G.positiveGroup q)
  have hdis := G.positiveGroups_disjoint hf.2.2 hf.1
  have hpart : G.totalDeficit q univ = ∑ A ∈ M, G.totalDeficit q (G.positiveGroup q A) := by
    rw [← G.totalDeficit_positiveGroup q univ, ← G.positiveGroups_cover q]
    exact sum_biUnion hdis
  have hsingle : G.totalDeficit q B = ∑ A ∈ S, G.totalDeficit q (G.positiveGroup q A) := by
    apply sum_biUnion
    intro A hA C hC hn
    exact hdis (mem_filter.mp hA).1 (mem_filter.mp hC).1 hn
  have hB : G.totalDeficit q univ = (∑ A ∈ L, G.totalDeficit q (G.positiveGroup q A)) +
      G.totalDeficit q B := by
    rw [hpart, hsingle]
    exact (sum_filter_add_sum_filter_not M p _).symm
  have hlarge : ∑ A ∈ L, G.totalDeficit q (G.positiveGroup q A) ≤ 4 * q := by
    have hcard := G.large_groups_card_le_four hf hn hq
    have hd (A : Finset V) (hA : A ∈ L) : G.totalDeficit q (G.positiveGroup q A) ≤ q := by
      rw [G.totalDeficit_positiveGroup]
      have ht := (G.mem_maximalTightShores.mp (mem_filter.mp hA).1).1.2
      rw [G.slack_eq_deficit_add_cut, ← G.totalDeficit_cast hf.1] at ht
      have hnon : 0 ≤ ((G.cutEdges A).card : ℤ) := by positivity
      exact_mod_cast (show (G.totalDeficit q A : ℤ) ≤ q by linarith)
    calc
      _ ≤ ∑ _A ∈ L, q := sum_le_sum hd
      _ = L.card * q := by simp
      _ ≤ _ := Nat.mul_le_mul_right q hcard
  have hsat (u : V) (hu : u ∈ B) (v : V) (hv : v ∈ B) (hne : u ≠ v) :
      G.multiplicity u v = μ := by
    obtain ⟨A, ha, huA⟩ := mem_biUnion.mp hu
    obtain ⟨C, hc, hvC⟩ := mem_biUnion.mp hv
    obtain ⟨haM, haSmall⟩ := mem_filter.mp ha
    obtain ⟨hcM, _⟩ := mem_filter.mp hc
    have hneq : A ≠ C := by
      intro he
      subst C
      have htwo : 2 ≤ (G.positiveGroup q A).card := by
        calc
          2 = ({u, v} : Finset V).card := by simp [hne]
          _ ≤ _ := card_le_card (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
      exact haSmall htwo
    exact G.positiveGroups_saturate_between hf hmax (G.mem_maximalTightShores.mp haM)
      (G.mem_maximalTightShores.mp hcM) hneq huA hvC
  exact Stiebitz.scaled_deficit_bound q μ _ _ _ B.card hB.le hlarge
    (G.singleton_clusters_deficit_bound hf.1 hsat)

end Stiebitz.Multigraph
