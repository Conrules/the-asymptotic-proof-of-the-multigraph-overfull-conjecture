import StiebitzOverfull.Critical
import StiebitzOverfull.RegularizationCounting

/-! Degree and cut estimates used for the two branches of the regular proof. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : Multigraph V E)

omit [DecidableEq E] in
theorem card_cut_lower {q μ : ℕ} (hreg : R.Regular q) (hμ : R.maxMultiplicity ≤ μ)
    (S : Finset V) : S.card * (q - μ * (S.card - 1)) ≤ (R.cutEdges S).card := by
  rw [cutEdges, R.betweenEdges_card_of_disjoint disjoint_compl_right]
  calc
    _ = ∑ _v ∈ S, (q - μ * (S.card - 1)) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      have hdeg : q = (∑ w ∈ S, R.multiplicity v w) + ∑ w ∈ Sᶜ, R.multiplicity v w := by
        rw [Finset.sum_add_sum_compl, ← R.degree_eq_sum_multiplicity, hreg v]
      rw [R.betweenEdges_singleton_card]
      have h := R.sum_multiplicity_le_of_mem hμ hv
      omega

theorem withoutInside_degree_eq_between_singleton (S : Finset V) {v : V} (hv : v ∈ S) :
    (R.withoutInside S).degree v = (R.betweenEdges {v} Sᶜ).card := by
  rw [R.withoutInside_degree_of_mem S v hv]
  congr 1
  ext e
  simp only [Finset.mem_inter, R.mem_incidentEdges, R.mem_cutEdges, R.mem_betweenEdges,
    Finset.mem_singleton, Finset.mem_compl, Incides]
  by_cases ht : R.tail e = v <;> by_cases hh : R.head e = v
  · exact (R.loopless e (ht.trans hh.symm)).elim
  · simp [ht, hh, hv]
  · simp [ht, hh, hv]
  · simp [ht, hh]

theorem card_cut_eq_sum_withoutInside_degrees (S : Finset V) :
    (R.cutEdges S).card = ∑ v ∈ S, (R.withoutInside S).degree v := by
  rw [cutEdges, R.betweenEdges_card_of_disjoint disjoint_compl_right]
  exact Finset.sum_congr rfl (fun v hv => (R.withoutInside_degree_eq_between_singleton S hv).symm)

theorem card_cut_upper {c : ℕ} (S : Finset V)
    (hout : ∀ v ∈ S, (R.withoutInside S).degree v ≤ c) : (R.cutEdges S).card ≤ S.card * c := by
  rw [R.card_cut_eq_sum_withoutInside_degrees]
  calc
    _ ≤ ∑ _v ∈ S, c := Finset.sum_le_sum hout
    _ = _ := by simp [Nat.mul_comm]

/-- §3's small-complement estimate, using integral bounds with all denominators cleared. -/
theorem regular_small_complement {q μ h : ℕ} (S : Finset V) (hq : 0 < q)
    (hreg : R.Regular q) (hμ : R.maxMultiplicity ≤ μ)
    (hN : μ * R.order ≤ 6 * q) (hsmall : 2 * μ * Sᶜ.card < q)
    (hout : ∀ v ∈ S, (R.withoutInside S).degree v ≤ μ * h) : Sᶜ.card ≤ 12 * h := by
  let m := Sᶜ.card
  have hl := R.card_cut_lower hreg hμ Sᶜ
  rw [R.cutEdges_compl] at hl
  have hu := R.card_cut_upper S hout
  have hc : 2 * (q - μ * (m - 1)) ≥ q := by
    have hmon : μ * (m - 1) ≤ μ * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hs : 2 * (μ * m) < q := by simpa only [Nat.mul_assoc] using hsmall
    omega
  have hu' : S.card * (μ * h) ≤ (6 * q) * h := by
    calc
      _ = (μ * S.card) * h := by ac_rfl
      _ ≤ (μ * R.order) * h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_le_univ S))
      _ ≤ _ := Nat.mul_le_mul_right _ hN
  have htotal : m * q ≤ (12 * h) * q := by
    calc
      _ ≤ m * (2 * (q - μ * (m - 1))) := Nat.mul_le_mul_left _ hc
      _ = 2 * (m * (q - μ * (m - 1))) := by ac_rfl
      _ ≤ 2 * (R.cutEdges S).card := Nat.mul_le_mul_left _ hl
      _ ≤ 2 * ((6 * q) * h) := Nat.mul_le_mul_left _ (hu.trans hu')
      _ = (2 * 6) * (h * q) := by ac_rfl
      _ = _ := by simp [Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right htotal hq

omit [Fintype V] in
theorem induce_degree_add_withoutInside (S : Finset V) (v : ↥S) :
    (R.induce S).degree v + (R.withoutInside S).degree v = R.degree v := by
  rw [R.induce_degree, withoutInside, R.onEdges_degree]
  have heq : R.incidentEdges v.val ∩ (R.insideEdges S)ᶜ = R.incidentEdges v.val \ R.insideEdges S := by
    ext e
    simp
  rw [heq, Nat.add_comm]
  exact Finset.card_sdiff_add_card_inter _ _

omit [DecidableEq E] in
theorem onEdges_card_cut_le (S : Finset V) (A : Finset E) :
    ((R.onEdges A).cutEdges S).card ≤ (R.cutEdges S).card := by
  let emb := Function.Embedding.subtype (fun e => e ∈ A)
  rw [← Finset.card_map emb]
  apply Finset.card_le_card
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
  exact R.mem_cutEdges.mpr ((R.onEdges A).mem_cutEdges.mp hf)

/-- The total degree deficit on the outside of a first failing prefix is at most
    its number of vertices plus the ambient boundary budget. -/
theorem critical_outside_deficit {q c : ℕ} (S : Finset V)
    (A : Finset ↥((R.insideEdges S)ᶜ)) (hreg : R.Regular q)
    (hnear : ∀ v, (R.withoutInside S).degree v ≤ ((R.withoutInside S).onEdges A).degree v + 1)
    (hout : ∀ v ∈ S, (R.withoutInside S).degree v ≤ c) :
    let F := (R.withoutInside S).onEdges A
    (∑ v ∈ Sᶜ, (q - (F.incidentEdges v ∩ F.insideEdges Sᶜ).card)) ≤ Sᶜ.card + S.card * c := by
  let F := (R.withoutInside S).onEdges A
  change (∑ v ∈ Sᶜ, (q - (F.incidentEdges v ∩ F.insideEdges Sᶜ).card)) ≤ Sᶜ.card + S.card * c
  have hbound (v : V) (hv : v ∈ Sᶜ) :
      q - (F.incidentEdges v ∩ F.insideEdges Sᶜ).card ≤ 1 + (F.withoutInside Sᶜ).degree v := by
    have heq := F.induce_degree_add_withoutInside Sᶜ ⟨v, hv⟩
    rw [F.induce_degree] at heq
    change (F.incidentEdges v ∩ F.insideEdges Sᶜ).card + (F.withoutInside Sᶜ).degree v =
      F.degree v at heq
    have hnv := hnear v
    rw [R.withoutInside_degree_of_notMem S v (Finset.mem_compl.mp hv), hreg v] at hnv
    change q ≤ F.degree v + 1 at hnv
    omega
  calc
    _ ≤ ∑ v ∈ Sᶜ, (1 + (F.withoutInside Sᶜ).degree v) := Finset.sum_le_sum hbound
    _ = Sᶜ.card + (F.cutEdges Sᶜ).card := by
      rw [Finset.sum_add_distrib, ← F.card_cut_eq_sum_withoutInside_degrees]
      simp
    _ ≤ Sᶜ.card + (R.cutEdges Sᶜ).card := Nat.add_le_add_left
      (((R.withoutInside S).onEdges_card_cut_le Sᶜ A).trans
        (R.onEdges_card_cut_le Sᶜ (R.insideEdges S)ᶜ)) _
    _ ≤ _ := Nat.add_le_add_left ((R.cutEdges_compl S).symm ▸ R.card_cut_upper S hout) _

end Stiebitz.Multigraph
