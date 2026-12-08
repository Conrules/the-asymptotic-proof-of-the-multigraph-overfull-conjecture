import StiebitzOverfull.Counting
import StiebitzOverfull.Critical
import StiebitzOverfull.RegularizationCounting
import Mathlib.Data.Sym.Card

/-!
# Realizing balanced degree demands under a multiplicity cap

The edge transfer in the regular-completion lemma moves an edge copy from a
vertex whose degree is too high to one whose degree is too low. Minimizing total
excess over the desired sequence avoids a separate relabelling argument.
-/

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Multigraph V E)

omit [DecidableEq E] in
theorem sum_degree_eq_twice_edge_card : ∑ v : V, G.degree v = 2 * Fintype.card E := by
  have hc := G.sum_degree_eq_twice_inside_add_cut Finset.univ
  have hi : G.insideEdges (Finset.univ : Finset V) = Finset.univ := by
    ext e
    simp
  have hcut : G.cutEdges (Finset.univ : Finset V) = ∅ := by
    ext e
    simp
  simpa [hi, hcut] using hc

omit [DecidableEq E] in
theorem exists_higher_multiplicity_at_other {u v : V} (h : G.degree v < G.degree u) :
    ∃ w, w ≠ u ∧ w ≠ v ∧ G.multiplicity v w < G.multiplicity u w := by
  have huv : u ≠ v := fun he => (lt_irrefl _ ((congrArg G.degree he) ▸ h))
  let W : Finset V := (Finset.univ.erase u).erase v
  have hsplit (f : V → ℕ) : (∑ w ∈ W, f w) + f v + f u = ∑ w : V, f w := by
    have hv : v ∈ (Finset.univ : Finset V).erase u := Finset.mem_erase.mpr
      ⟨huv.symm, Finset.mem_univ _⟩
    rw [Finset.sum_erase_add _ f hv, Finset.sum_erase_add _ f (Finset.mem_univ u)]
  have hU := hsplit (G.multiplicity u)
  have hV := hsplit (G.multiplicity v)
  rw [G.multiplicity_self, add_zero, ← G.degree_eq_sum_multiplicity] at hU
  rw [G.multiplicity_self, add_zero, G.multiplicity_comm v u,
    ← G.degree_eq_sum_multiplicity] at hV
  have hsum : (∑ w ∈ W, G.multiplicity v w) < ∑ w ∈ W, G.multiplicity u w := by omega
  obtain ⟨w, hw, hwt⟩ := Finset.exists_lt_of_sum_lt hsum
  have hwv := Finset.mem_erase.mp hw
  exact ⟨w, (Finset.mem_erase.mp hwv.2).1, hwv.1, hwt⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- Change only the endpoints of one edge copy. -/
def replaceEdge (e : E) (u v : V) (huv : u ≠ v) : Multigraph V E where
  tail f := if f = e then u else G.tail f
  head f := if f = e then v else G.head f
  loopless f := by by_cases hf : f = e <;> simp [hf, huv, G.loopless f]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem incides_iff_of_hasEndpoints {u v : V} {e : E} (he : G.HasEndpoints u v e) (x : V) :
    G.Incides x e ↔ x = u ∨ x = v := by
  rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · simp only [Incides, ht, hh, eq_comm]
  · simp only [Incides, ht, hh, eq_comm, or_comm]

omit [Fintype V] [DecidableEq V] in
private theorem card_filter_change (e : E) (p r : E → Prop) [DecidablePred p] [DecidablePred r]
    (h : ∀ f ≠ e, p f ↔ r f) :
    ((Finset.univ : Finset E).filter r).card + (if p e then 1 else 0) =
      ((Finset.univ : Finset E).filter p).card + (if r e then 1 else 0) := by
  have he (s : Finset E) : (s.erase e).card + (if e ∈ s then 1 else 0) = s.card := by
    by_cases hem : e ∈ s
    · simpa only [hem, ↓reduceIte] using Finset.card_erase_add_one hem
    · simp [hem, Finset.erase_eq_of_notMem]
  have hsets : ((Finset.univ : Finset E).filter p).erase e = (Finset.univ.filter r).erase e := by
    ext f
    by_cases hfe : f = e
    · simp [hfe]
    · simp [hfe, h f hfe]
  have hp := he ((Finset.univ : Finset E).filter p)
  have hr := he ((Finset.univ : Finset E).filter r)
  rw [hsets] at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hr
  omega

omit [Fintype V] in
theorem replaceEdge_degree_balance (e : E) (u v : V) (huv : u ≠ v) (x : V) :
    (G.replaceEdge e u v huv).degree x + (if G.Incides x e then 1 else 0) =
      G.degree x + (if x = u ∨ x = v then 1 else 0) := by
  have h := card_filter_change e (G.Incides x) ((G.replaceEdge e u v huv).Incides x)
    (fun f hf => by simp [Incides, replaceEdge, hf])
  have hs : (G.replaceEdge e u v huv).Incides x e ↔ x = u ∨ x = v := by
    simp only [Incides, replaceEdge, ↓reduceIte, eq_comm]
  simpa only [degree, incidentEdges, hs] using h

omit [Fintype V] in
theorem replaceEdge_multiplicity_balance (e : E) (u v : V) (huv : u ≠ v) (a b : V) :
    (G.replaceEdge e u v huv).multiplicity a b + (if G.HasEndpoints a b e then 1 else 0) =
      G.multiplicity a b + (if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0) := by
  have h := card_filter_change e (G.HasEndpoints a b) ((G.replaceEdge e u v huv).HasEndpoints a b)
    (fun f hf => by simp [HasEndpoints, replaceEdge, hf])
  have hs : (G.replaceEdge e u v huv).HasEndpoints a b e ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    simp only [HasEndpoints, replaceEdge, ↓reduceIte, eq_comm, and_comm]
  simpa only [multiplicity, edgesBetween, hs] using h

/-- Transfer one edge from `u` to `v` without exceeding the multiplicity cap. -/
theorem exists_degree_transfer {μ : ℕ} {u v : V} (h : G.degree v < G.degree u)
    (hcap : ∀ a b, G.multiplicity a b ≤ μ) :
    ∃ H : Multigraph V E, H.degree u + 1 = G.degree u ∧ H.degree v = G.degree v + 1 ∧
      (∀ x, x ≠ u → x ≠ v → H.degree x = G.degree x) ∧ ∀ a b, H.multiplicity a b ≤ μ := by
  have huv : u ≠ v := fun he => (lt_irrefl _ ((congrArg G.degree he) ▸ h))
  obtain ⟨w, hwu, hwv, hw⟩ := G.exists_higher_multiplicity_at_other h
  have hpos : 0 < (G.edgesBetween u w).card := (Nat.zero_le _).trans_lt hw
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  let H := G.replaceEdge e v w hwv.symm
  have h_old (x : V) : G.Incides x e ↔ x = u ∨ x = w :=
    G.incides_iff_of_hasEndpoints (G.mem_edgesBetween.mp he) x
  have hd (x : V) := G.replaceEdge_degree_balance e v w hwv.symm x
  change ∀ x : V, H.degree x + (if G.Incides x e then 1 else 0) =
    G.degree x + (if x = v ∨ x = w then 1 else 0) at hd
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · simpa [h_old, huv, hwu.symm] using hd u
  · simpa [h_old, huv.symm, hwv.symm] using hd v
  · intro x hxu hxv
    have hx := hd x
    rw [if_congr (h_old x) rfl rfl] at hx
    by_cases hxw : x = w
    · subst x
      simpa [hwu, hwv] using hx
    · simpa [hxu, hxv, hxw] using hx
  · intro a b
    have hab := G.replaceEdge_multiplicity_balance e v w hwv.symm a b
    change H.multiplicity a b + (if G.HasEndpoints a b e then 1 else 0) =
      G.multiplicity a b + (if (a = v ∧ b = w) ∨ (a = w ∧ b = v) then 1 else 0) at hab
    by_cases hnew : (a = v ∧ b = w) ∨ (a = w ∧ b = v)
    · have hroom : G.multiplicity a b < μ := by
        rcases hnew with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
          exact hw.trans_le (hcap u w)
        · rw [ha, hb, G.multiplicity_comm]
          exact hw.trans_le (hcap u w)
      simp only [hnew, ↓reduceIte] at hab
      omega
    · simp only [hnew, ↓reduceIte, add_zero] at hab
      have hcap' := hcap a b
      omega

/-- A balanced target degree function can be reached by unit edge transfers
on a fixed set of edge copies. -/
theorem exists_on_fixed_edges_of_balanced {μ : ℕ} (target : V → ℕ)
    (hbal : ∀ u v, target u ≤ target v + 1)
    (hsum : ∑ v : V, target v = 2 * Fintype.card E)
    (hstart : ∃ H : Multigraph V E, ∀ u v, H.multiplicity u v ≤ μ) :
    ∃ H : Multigraph V E, (∀ v, H.degree v = target v) ∧ ∀ u v, H.multiplicity u v ≤ μ := by
  classical
  let excess (H : Multigraph V E) := ∑ v : V, (H.degree v - target v)
  let P (k : ℕ) : Prop := ∃ H : Multigraph V E, (∀ u v, H.multiplicity u v ≤ μ) ∧ excess H = k
  obtain ⟨G, hG⟩ := hstart
  have hp : ∃ k, P k := ⟨excess G, G, hG, rfl⟩
  obtain ⟨R, hcap, hmin⟩ := Nat.find_spec hp
  by_cases heq : ∀ v, R.degree v = target v
  · exact ⟨R, heq, hcap⟩
  have hsumR : ∑ v : V, R.degree v = ∑ v : V, target v :=
    R.sum_degree_eq_twice_edge_card.trans hsum.symm
  obtain ⟨x, hx⟩ := not_forall.mp heq
  have hu : ∃ u, target u < R.degree u := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have hlt := Finset.sum_lt_sum (fun v (_ : v ∈ Finset.univ) => hno v)
      ⟨x, Finset.mem_univ _, lt_of_le_of_ne (hno x) hx⟩
    exact (ne_of_lt hlt) hsumR
  have hv : ∃ v, R.degree v < target v := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have hlt := Finset.sum_lt_sum (fun v (_ : v ∈ Finset.univ) => hno v)
      ⟨x, Finset.mem_univ _, lt_of_le_of_ne (hno x) (fun he => hx he.symm)⟩
    exact (ne_of_lt hlt) hsumR.symm
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  have hlt : R.degree v < R.degree u := by have := hbal v u; omega
  obtain ⟨H, hdu, hdv, hdrest, hH⟩ := R.exists_degree_transfer hlt hcap
  have hdec_u : H.degree u - target u < R.degree u - target u := by omega
  have hdec_v : H.degree v - target v = R.degree v - target v := by omega
  have hdec : excess H < excess R := by
    apply Finset.sum_lt_sum
    · intro w _
      by_cases hwu : w = u
      · subst w
        exact hdec_u.le
      by_cases hwv : w = v
      · subst w
        exact hdec_v.le
      · rw [hdrest w hwu hwv]
    · exact ⟨u, Finset.mem_univ _, hdec_u⟩
  have hminH := Nat.find_min' hp ⟨H, hH, rfl⟩
  exact (hdec.not_ge (hmin ▸ hminH)).elim

/-- One of the available parallel edge copies for an unordered vertex pair. -/
abbrev CapacityEdge (V : Type) (μ : ℕ) := { p : Sym2 V // ¬p.IsDiag } × Fin μ

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- The complete multigraph in which each distinct pair has multiplicity `μ`. -/
noncomputable def completeCapacity (V : Type) (μ : ℕ) : Multigraph V (CapacityEdge V μ) where
  tail e := e.1.val.out.1
  head e := e.1.val.out.2
  loopless e h := e.1.property ((Quot.out_eq e.1.val) ▸ Sym2.mk_isDiag_iff.mpr h)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem completeCapacity_hasEndpoints (μ : ℕ) (u v : V) (e : CapacityEdge V μ) :
    (completeCapacity V μ).HasEndpoints u v e ↔ e.1.val = s(u, v) := by
  calc
    _ ↔ s(e.1.val.out.1, e.1.val.out.2) = s(u, v) := Sym2.eq_iff.symm
    _ ↔ _ := by rw [Sym2.mk, Quot.out_eq]

theorem completeCapacity_multiplicity_of_ne (μ : ℕ) {u v : V} (huv : u ≠ v) :
    (completeCapacity V μ).multiplicity u v = μ := by
  let G := completeCapacity V μ
  let f : ↥(G.edgesBetween u v) ≃ Fin μ := {
    toFun := fun e => e.val.2
    invFun := fun i => ⟨(⟨s(u, v), fun h => huv (Sym2.mk_isDiag_iff.mp h)⟩, i),
      G.mem_edgesBetween.mpr ((completeCapacity_hasEndpoints μ u v _).mpr rfl)⟩
    left_inv := by
      intro e
      have he := (completeCapacity_hasEndpoints μ u v e.val).mp (G.mem_edgesBetween.mp e.property)
      apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext he.symm
      · rfl
    right_inv := fun _ => rfl
  }
  change (G.edgesBetween u v).card = μ
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr f).trans (Fintype.card_fin μ)

theorem completeCapacity_multiplicity_le (μ : ℕ) (u v : V) :
    (completeCapacity V μ).multiplicity u v ≤ μ := by
  by_cases huv : u = v
  · subst v
    simp
  · rw [completeCapacity_multiplicity_of_ne μ huv]

theorem completeCapacity_degree (μ : ℕ) (v : V) :
    (completeCapacity V μ).degree v = μ * (Fintype.card V - 1) := by
  let G := completeCapacity V μ
  change G.degree v = _
  rw [G.degree_eq_sum_multiplicity, ← Finset.sum_erase_add _ _ (Finset.mem_univ v),
    G.multiplicity_self, add_zero]
  calc
    _ = ∑ _ ∈ (Finset.univ : Finset V).erase v, μ := by
      apply Finset.sum_congr rfl
      intro w hw
      exact completeCapacity_multiplicity_of_ne μ (Finset.mem_erase.mp hw).1.symm
    _ = _ := by simp [Nat.mul_comm]

/-- A balanced, capped degree sequence of even sum has a loopless multigraph
realization. This is the internal-degree step of the regular-completion proof. -/
theorem exists_balanced_degree_realization (μ : ℕ) (target : V → ℕ)
    (hbal : ∀ u v, target u ≤ target v + 1)
    (hcap : ∀ v, target v ≤ μ * (Fintype.card V - 1)) (heven : Even (∑ v : V, target v)) :
    ∃ s : Finset (CapacityEdge V μ), ∃ H : Multigraph V ↥s,
      (∀ v, H.degree v = target v) ∧ ∀ u v, H.multiplicity u v ≤ μ := by
  let G := completeCapacity V μ
  obtain ⟨m, hm⟩ := heven
  have hm2 : ∑ v : V, target v = 2 * m := by omega
  have ht : 2 * m ≤ 2 * Fintype.card (CapacityEdge V μ) := by
    rw [← hm2, ← G.sum_degree_eq_twice_edge_card]
    exact Finset.sum_le_sum (fun v _ => (hcap v).trans_eq (completeCapacity_degree μ v).symm)
  obtain ⟨s, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (CapacityEdge V μ)))
    (by simp only [Finset.card_univ]; omega : m ≤ Finset.univ.card)
  have hsum : ∑ v : V, target v = 2 * Fintype.card ↥s := by
    rw [Fintype.card_coe, hcard, hm2]
  refine ⟨s, exists_on_fixed_edges_of_balanced target hbal hsum ⟨G.onEdges s, ?_⟩⟩
  intro u v
  exact (G.onEdges_multiplicity_le s u v).trans (completeCapacity_multiplicity_le μ u v)

end Stiebitz.Multigraph
