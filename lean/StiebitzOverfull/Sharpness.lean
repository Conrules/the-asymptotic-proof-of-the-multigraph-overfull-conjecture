import StiebitzOverfull.Basic
import StiebitzOverfull.SharpnessSupport

/-!
The weighted Petersen obstruction in the sharpness appendix. The parameter
`k` is `q - 3`, so a cycle position has one copy and a spoke has `k + 1`.
-/

open Finset
open scoped BigOperators

namespace Stiebitz.Petersen

def weight (k : ℕ) (p : Position) : ℕ := if Cycle p then 1 else k + 1

abbrev Copy (k : ℕ) := Σ p : Position, Fin (weight k p)

def weighted (k : ℕ) : Multigraph Vertex (Copy k) where
  tail e := tail e.1
  head e := head e.1
  loopless e := loopless e.1

theorem weighted_incides {k : ℕ} (v : Vertex) (e : Copy k) :
    (weighted k).Incides v e ↔ Incides v e.1 := Iff.rfl

private theorem card_copies (k : ℕ) (P : Position → Prop) [DecidablePred P] :
    (univ.filter (fun e : Copy k => P e.1)).card =
      (univ.filter P).card + k * (univ.filter (fun p => P p ∧ ¬ Cycle p)).card := by
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hconst : (∑ _e : Fin (weight k p), if P p then (1 : ℕ) else 0) =
      if P p then weight k p else 0 := by
    by_cases hp : P p <;> simp [hp]
  rw [hconst]
  by_cases hp : P p <;> by_cases hc : Cycle p <;>
    simp [hp, hc, weight, Nat.add_comm]

theorem weighted_degree (k : ℕ) (v : Vertex) :
    (weighted k).degree v = k + 3 := by
  change (univ.filter (fun e : Copy k => Incides v e.1)).card = k + 3
  rw [card_copies, incident_count, incident_spoke_count]
  omega

theorem weighted_regular (k : ℕ) : (weighted k).Regular (k + 3) := weighted_degree k

theorem weighted_oddCapacity (k : ℕ) : (weighted k).OddCapacity (k + 3) := by
  intro S ho
  have he : S.card % 2 = 1 := Nat.odd_iff.mp ho
  obtain ⟨hc, hs⟩ := shape_odd_capacity S he
  change 2 * (univ.filter (fun e : Copy k => Contained S e.1)).card ≤ (k + 3) * (S.card - 1)
  rw [card_copies]
  calc
    _ = 2 * (univ.filter (Contained S)).card +
        k * (2 * (univ.filter (fun p => Contained S p ∧ ¬ Cycle p)).card) := by ring
    _ ≤ 3 * (S.card - 1) + k * (S.card - 1) := Nat.add_le_add hc (Nat.mul_le_mul_left k hs)
    _ = _ := by ring

theorem total_cycle_copies (k : ℕ) :
    (univ.filter (fun e : Copy k => Cycle e.1)).card = 10 := by
  rw [card_copies, total_cycle_count]
  simp

private theorem color_at_vertex {k : ℕ} {c : Copy k → Fin (k + 3)}
    (hc : (weighted k).ProperColoring c) (v : Vertex) (t : Fin (k + 3)) :
    ∃! e : Copy k, (weighted k).Incides v e ∧ c e = t := by
  let S := (weighted k).incidentEdges v
  have inj : Set.InjOn c ↑S := by
    intro e he f hf hcol
    by_contra hne
    exact hc hne ⟨v, (weighted k).mem_incidentEdges.mp he, (weighted k).mem_incidentEdges.mp hf⟩ hcol
  have full : S.image c = univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn inj, Finset.card_univ, Fintype.card_fin]
    exact (weighted_degree k v).ge
  have ht : t ∈ S.image c := by rw [full]; exact Finset.mem_univ _
  obtain ⟨e, he, het⟩ := Finset.mem_image.mp ht
  refine ⟨e, ⟨(weighted k).mem_incidentEdges.mp he, het⟩, ?_⟩
  rintro f ⟨hf, hft⟩
  exact inj ((weighted k).mem_incidentEdges.mpr hf) he (hft.trans het.symm)

private theorem color_cycle_count {k : ℕ} {c : Copy k → Fin (k + 3)}
    (hc : (weighted k).ProperColoring c) (t : Fin (k + 3)) :
    (univ.filter (fun e : Copy k => c e = t ∧ Cycle e.1)).card = 0 ∨
    (univ.filter (fun e : Copy k => c e = t ∧ Cycle e.1)).card = 4 := by
  let S : Finset (Copy k) := univ.filter (fun e => c e = t)
  let M : Finset Position := S.image Sigma.fst
  have hinj : Set.InjOn ((Sigma.fst : Copy k → Position)) ↑S := by
    intro e he f hf hpos
    by_contra hne
    have he' : c e = t := (Finset.mem_filter.mp he).2
    have hf' : c f = t := (Finset.mem_filter.mp hf).2
    apply hc hne _ (he'.trans hf'.symm)
    exact ⟨tail e.1, Or.inl rfl, Or.inl (congrArg tail hpos.symm)⟩
  have filter_image (P : Position → Prop) [DecidablePred P] :
      (M.filter P).card = (univ.filter (fun e : Copy k => c e = t ∧ P e.1)).card := by
    have himage : M.filter P = (univ.filter (fun e : Copy k => c e = t ∧ P e.1)).image Sigma.fst := by
      ext p
      simp only [M, S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hp⟩
        exact ⟨e, ⟨he, hp⟩, rfl⟩
      · rintro ⟨e, ⟨he, hp⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, hp⟩
    rw [himage]
    apply Finset.card_image_of_injOn
    intro e he f hf hpos
    exact hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩) hpos
  have hperfect (v : Vertex) : (M.filter (Incides v)).card = 1 := by
    rw [filter_image, ← Fintype.existsUnique_iff_card_one]
    simpa only [weighted_incides, and_comm] using color_at_vertex hc v t
  simpa only [filter_image] using cycle_count_of_perfect M hperfect

/-- The ten cycle edges cannot be split into color classes of four or zero. -/
theorem weighted_not_edgeColorable (k : ℕ) : ¬ (weighted k).EdgeColorable (k + 3) := by
  rintro ⟨c, hc⟩
  have cycle_partition : (∑ t : Fin (k + 3),
      (univ.filter (fun e : Copy k => c e = t ∧ Cycle e.1)).card) = 10 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have single (e : Copy k) : (∑ t : Fin (k + 3),
        if c e = t ∧ Cycle e.1 then (1 : ℕ) else 0) = if Cycle e.1 then 1 else 0 := by
      by_cases h : Cycle e.1
      · simp [h, eq_comm]
      · simp [h]
    simp_rw [single]
    rw [← Finset.card_filter]
    exact total_cycle_copies k
  have hdiv : 4 ∣ ∑ t : Fin (k + 3),
      (univ.filter (fun e : Copy k => c e = t ∧ Cycle e.1)).card := by
    apply Finset.dvd_sum
    intro t _
    rcases color_cycle_count hc t with h | h <;> simp [h]
  rw [cycle_partition] at hdiv
  omega

end Stiebitz.Petersen

