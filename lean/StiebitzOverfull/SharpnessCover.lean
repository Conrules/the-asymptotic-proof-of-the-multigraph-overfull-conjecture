import StiebitzOverfull.Sharpness

/-! Integer twofold perfect-matching covers in the sharpness construction. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Multigraph

variable {V E I : Type} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]

/-- Exactly two occurrences of every edge in a family of perfect matchings.
    The index set may repeat a matching. -/
structure TwofoldCover (G : Multigraph V E) (q : ℕ) where
  matching : I → Finset E
  size : Fintype.card I = 2 * q
  perfect : ∀ i v, ∃! e, e ∈ matching i ∧ G.Incides v e
  twice : ∀ e, (univ.filter (fun i => e ∈ matching i)).card = 2

variable {G : Multigraph V E} {q : ℕ}

/-- Every twofold cover certifies all odd-set capacity inequalities. -/
theorem TwofoldCover.oddCapacity (D : TwofoldCover (I := I) G q) :
    G.OddCapacity q := by
  intro S hS
  let A := fun i : I => (G.insideEdges S).filter (fun e => e ∈ D.matching i)
  have hbound (i : I) : 2 * (A i).card ≤ S.card - 1 := by
    have hM : G.EdgeMatching (A i) := by
      intro e f he hf hne hadj
      obtain ⟨v, hev, hfv⟩ := hadj
      obtain ⟨x, _, hx⟩ := D.perfect i v
      exact hne ((hx e ⟨(Finset.mem_filter.mp he).2, hev⟩).trans
        (hx f ⟨(Finset.mem_filter.mp hf).2, hfv⟩).symm)
    have hb := hM.two_card_le_of_inside G (Finset.filter_subset _ _)
    obtain ⟨k, hk⟩ := hS
    omega
  have htally : (∑ i : I, (A i).card) = 2 * (G.insideEdges S).card := by
    change (∑ i : I, ((G.insideEdges S).filter (fun e => e ∈ D.matching i)).card) = _
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, D.twice]
    simp [Nat.mul_comm]
  have hsum := Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ => hbound i)
  rw [← Finset.mul_sum, htally] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D.size] at hsum
  change 2 * (2 * (G.insideEdges S).card) ≤ (2 * q) * (S.card - 1) at hsum
  rw [Nat.mul_assoc] at hsum
  exact Nat.le_of_mul_le_mul_left hsum (by decide : 0 < 2)

/-- Counting the occurrences of edges incident with one vertex gives regularity. -/
theorem TwofoldCover.regular (D : TwofoldCover (I := I) G q) : G.Regular q := by
  intro v
  let A := fun i : I => (G.incidentEdges v).filter (fun e => e ∈ D.matching i)
  have hone (i : I) : (A i).card = 1 := by
    have he : (fun e => e ∈ D.matching i ∧ G.Incides v e) =
        (fun e => G.Incides v e ∧ e ∈ D.matching i) := by ext e; exact and_comm
    have h := D.perfect i v
    rw [he, Fintype.existsUnique_iff_card_one] at h
    simpa [A, Multigraph.incidentEdges, Finset.filter_filter] using h
  have htally : (∑ i : I, (A i).card) = 2 * G.degree v := by
    change (∑ i : I, ((G.incidentEdges v).filter (fun e => e ∈ D.matching i)).card) = _
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, D.twice]
    simp [Multigraph.degree, Nat.mul_comm]
  simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, D.size] at htally
  change 2 * q = 2 * G.degree v at htally
  omega

end Stiebitz.Multigraph

namespace Stiebitz.Petersen

abbrev Index (k : ℕ) := Fin 5 ⊕ Fin (2 * k + 1)

def coverMatching (k : ℕ) (t : Index k) : Finset (Copy k) :=
  match t with
  | .inl i => univ.filter (fun e => e.1 ∈ matching i.succ ∧ e.2.val = 0)
  | .inr j => univ.filter (fun e => ¬ Cycle e.1 ∧ e.2.val = (j.val + 1) / 2)

private theorem coverMatching_perfect (k : ℕ) (t : Index k) (v : Vertex) :
    ∃! e, e ∈ coverMatching k t ∧ (weighted k).Incides v e := by
  cases t with
  | inl i =>
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (matching_perfect i.succ v)
    have hx : p ∈ matching i.succ ∧ Incides v p := by
      apply Finset.mem_filter.mp
      rw [hp]
      exact Finset.mem_singleton_self p
    have hk : 0 < weight k p := by
      unfold weight
      split <;> omega
    refine ⟨⟨p, ⟨0, hk⟩⟩, ⟨by simp [coverMatching, hx.1], hx.2⟩, ?_⟩
    rintro ⟨p', f⟩ ⟨hf, hi⟩
    have hh := (Finset.mem_filter.mp hf).2
    obtain ⟨hm, hz⟩ := hh
    have hp' : p' ∈ (matching i.succ).filter (Incides v) :=
      Finset.mem_filter.mpr ⟨hm, hi⟩
    rw [hp, Finset.mem_singleton] at hp'
    subst p'
    congr
    exact Fin.ext hz
  | inr j =>
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (matching_perfect 0 v)
    have hx : p ∈ matching 0 ∧ Incides v p := by
      apply Finset.mem_filter.mp
      rw [hp]
      exact Finset.mem_singleton_self p
    have hsp := (matching_spokes p).mp hx.1
    have hj := j.isLt
    have hk : (j.val + 1) / 2 < weight k p := by
      rw [weight, if_neg hsp]
      omega
    refine ⟨⟨p, ⟨(j.val + 1) / 2, hk⟩⟩, ⟨by simp [coverMatching, hsp], hx.2⟩, ?_⟩
    rintro ⟨p', f⟩ ⟨hf, hi⟩
    have hh := (Finset.mem_filter.mp hf).2
    obtain ⟨hm, hz⟩ := hh
    have hp' : p' ∈ (matching 0).filter (Incides v) :=
      Finset.mem_filter.mpr ⟨(matching_spokes p').mpr hm, hi⟩
    rw [hp, Finset.mem_singleton] at hp'
    subst p'
    congr
    exact Fin.ext hz

private theorem singles_cycle : ∀ p : Position, Cycle p →
    (univ.filter (fun i : Fin 5 => p ∈ matching i.succ)).card = 2 := by decide

private theorem singles_spoke : ∀ p : Position, ¬ Cycle p →
    (univ.filter (fun i : Fin 5 => p ∈ matching i.succ)).card = 1 := by decide

private theorem spoke_repetitions (k x : ℕ) (hx : x < k + 1) :
    (univ.filter (fun j : Fin (2 * k + 1) => (j.val + 1) / 2 = x)).card =
      if x = 0 then 1 else 2 := by
  by_cases hz : x = 0
  · subst x
    have he : univ.filter (fun j : Fin (2 * k + 1) => (j.val + 1) / 2 = 0) =
        ({⟨0, by omega⟩} : Finset (Fin (2 * k + 1))) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [Fin.ext_iff]
      simp
    rw [if_pos rfl, he, Finset.card_singleton]
  · let a : Fin (2 * k + 1) := ⟨2 * x - 1, by omega⟩
    let b : Fin (2 * k + 1) := ⟨2 * x, by omega⟩
    have hab : a ≠ b := by
      intro he
      have hval := congrArg Fin.val he
      dsimp [a, b] at hval
      omega
    have he : univ.filter (fun j : Fin (2 * k + 1) => (j.val + 1) / 2 = x) = {a, b} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      dsimp [a, b]
      omega
    simp [he, hab, hz]

private theorem split_card (k : ℕ) (e : Copy k) :
    (univ.filter (fun t => e ∈ coverMatching k t)).card =
      (univ.filter (fun i : Fin 5 => e.1 ∈ matching i.succ ∧ e.2.val = 0)).card +
      (univ.filter (fun j : Fin (2 * k + 1) =>
        ¬ Cycle e.1 ∧ e.2.val = (j.val + 1) / 2)).card := by
  simp_rw [Finset.card_filter]
  rw [Fintype.sum_sum_type]
  simp [coverMatching]

private theorem coverMatching_twice (k : ℕ) (e : Copy k) :
    (univ.filter (fun t => e ∈ coverMatching k t)).card = 2 := by
  rw [split_card]
  have he := e.2.isLt
  change e.2.val < weight k e.1 at he
  by_cases hcycle : Cycle e.1
  · have hz : e.2.val = 0 := by
      have hw : weight k e.1 = 1 := if_pos hcycle
      have he' : e.2.val < 1 := hw ▸ he
      omega
    simpa [hz, hcycle] using singles_cycle e.1 hcycle
  · have hw : weight k e.1 = k + 1 := if_neg hcycle
    have he' : e.2.val < k + 1 := hw ▸ he
    have hr := spoke_repetitions k e.2.val he'
    have hf (a : ℕ) : (univ.filter (fun j : Fin (2 * k + 1) => a = (j.val + 1) / 2)) =
        univ.filter (fun j => (j.val + 1) / 2 = a) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    by_cases hz : e.2.val = 0
    · simp only [hz, and_true, hcycle, not_false_eq_true, true_and] at hr ⊢
      rw [singles_spoke e.1 hcycle]
      rw [hf, hr]
      decide
    · simp only [hz, and_false, filter_false, card_empty, zero_add, hcycle,
        not_false_eq_true, true_and, if_false] at hr ⊢
      rw [hf, hr]

theorem cover_count (k : ℕ) : Fintype.card (Index k) = 2 * (k + 3) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The weighted Petersen graph has a twice-cover with 2q perfect matchings. -/
def twofoldCover (k : ℕ) : Multigraph.TwofoldCover (I := Index k) (weighted k) (k + 3) where
  matching := coverMatching k
  size := cover_count k
  perfect := coverMatching_perfect k
  twice := coverMatching_twice k

end Stiebitz.Petersen

