import StiebitzOverfull.RegularizationFlowCut

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E)

omit [DecidableEq E] in
private theorem ParentForest.sum_slack_fibers {G : Multigraph V E} (P : G.ParentForest) (q : ℕ) (U : Finset V) :
    ∑ r : V, G.slack q (U.filter (fun v => P.componentRoot v = r)) = G.slack q U := by
  classical
  let B (r : V) := U.filter (fun v => P.componentRoot v = r)
  have hv : U.card = ∑ r : V, (B r).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hins (r : V) : G.insideEdges (B r) =
      (G.insideEdges U).filter (fun e => P.componentRoot (G.tail e) = r) := by
    ext e
    simp only [mem_insideEdges, B, mem_filter, P.same_component e]
    tauto
  have he : (G.insideEdges U).card = ∑ r : V, (G.insideEdges (B r)).card := by
    simp_rw [hins]
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  change ∑ r : V, G.slack q (B r) = G.slack q U
  simp_rw [slack]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  exact congrArg₂ (· - ·) (congrArg ((q : ℤ) * ·) (by exact_mod_cast hv.symm))
    (congrArg ((2 : ℤ) * ·) (by exact_mod_cast he.symm))

omit [DecidableEq E] in
private theorem ParentForest.even_small_slack_fibers {G : Multigraph V E} (P : G.ParentForest) {q : ℕ}
    (hd : G.maxDegree ≤ q) (hoc : G.OddCapacity q) {U : Finset V}
    (hU : G.slack q U < (q : ℤ)) (r : V) : Even (U.filter (fun v => P.componentRoot v = r)).card := by
  by_contra hn
  let B (t : V) := U.filter (fun v => P.componentRoot v = t)
  have hn' : Odd (B r).card := Nat.not_even_iff_odd.mp hn
  have hlo := G.slack_ge_of_oddCapacity hoc hn'
  have hsum : G.slack q (B r) ≤ ∑ t : V, G.slack q (B t) := by
    calc
      _ = ∑ t ∈ {r}, G.slack q (B t) := by simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro t _ _
        rw [G.slack_eq_deficit_add_cut]
        exact add_nonneg (G.deficit_nonneg hd _) (by positivity))
  exact (not_le_of_gt hU) (hlo.trans (hsum.trans_eq (P.sum_slack_fibers q U)))

private theorem individual_phase_split (f q : ℕ) (hF : f ≤ q) (z : ℤ)
    (hz : if Odd f then |z| = 1 else z = 0) :
    let l := f / 2 + if 0 < z then 1 else 0
    let r := f / 2 + if z < 0 then 1 else 0
    l + r = f ∧ (l : ℤ) - (r : ℤ) = z ∧ l ≤ (q + 1) / 2 ∧ r ≤ (q + 1) / 2 := by
  dsimp
  by_cases hodd : Odd f
  · rw [if_pos hodd] at hz
    rw [Nat.odd_iff] at hodd
    by_cases hneg : z < 0
    · rw [abs_of_neg hneg] at hz
      have he : z = -1 := by omega
      rw [he]
      norm_num
      omega
    · rw [abs_of_nonneg (le_of_not_gt hneg)] at hz
      rw [hz]
      norm_num
      omega
  · rw [if_neg hodd] at hz
    have he := Nat.not_odd_iff_even.mp hodd
    rw [Nat.even_iff] at he
    rw [hz]
    norm_num
    omega

omit [DecidableEq E] in
private theorem parent_phases_small_component {q : ℕ} {B : Finset V} (hBeven : Even B.card)
    {l r z : ℤ} (hs : l + r = G.deficit q B) (hz : l - r = z)
    (hcut : |z| ≤ ((G.cutEdges B).card : ℤ) + 1) :
    2 * l ≤ G.slack q B ∧ 2 * r ≤ G.slack q B := by
  have hslack := G.slack_eq_deficit_add_cut q B
  rw [← hs] at hslack
  have heven : G.slack q B % 2 = 0 := by
    obtain ⟨k, hk⟩ := hBeven
    have hc : (B.card : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hk
    rw [slack, hc]
    have he : (q : ℤ) * ((k : ℤ) + (k : ℤ)) - 2 * ((G.insideEdges B).card : ℤ) =
        2 * ((q : ℤ) * (k : ℤ) - ((G.insideEdges B).card : ℤ)) := by ring
    rw [he]
    omega
  have hcl := abs_le.mp hcut
  constructor <;> omega

/-- Split every degree deficit into two columns. Their total sizes differ
by at most one. If an old shore has slack below `q`, either column sends
at most half its slack out of that shore. -/
theorem exists_deficit_phase_split (q : ℕ) (hd : G.maxDegree ≤ q) (hoc : G.OddCapacity q) :
    ∃ left right : V → ℕ, (∀ v, left v + right v = q - G.degree v) ∧
      (∀ v, left v ≤ (q + 1) / 2) ∧ (∀ v, right v ≤ (q + 1) / 2) ∧
      (∑ v : V, left v) ≤ (∑ v : V, right v) + 1 ∧
      (∑ v : V, right v) ≤ (∑ v : V, left v) + 1 ∧
      ∀ U : Finset V, Even U.card → G.slack q U < (q : ℤ) →
        (2 * (∑ v ∈ U, left v) + 2 * (G.insideEdges U).card ≤ q * U.card) ∧
        (2 * (∑ v ∈ U, right v) + 2 * (G.insideEdges U).card ≤ q * U.card) := by
  classical
  obtain ⟨P⟩ := G.exists_parentForest
  let f (v : V) := q - G.degree v
  obtain ⟨z, hz, hglobal, hcomponent⟩ := P.exists_slotSigns f
  let left (v : V) := f v / 2 + if 0 < z v then 1 else 0
  let right (v : V) := f v / 2 + if z v < 0 then 1 else 0
  have hsplit (v : V) : left v + right v = f v ∧ (left v : ℤ) - (right v : ℤ) = z v ∧
      left v ≤ (q + 1) / 2 ∧ right v ≤ (q + 1) / 2 :=
    individual_phase_split (f v) q (Nat.sub_le _ _) (z v) (hz v)
  have hdiff (U : Finset V) : (∑ v ∈ U, (left v : ℤ)) - (∑ v ∈ U, (right v : ℤ)) = ∑ v ∈ U, z v := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun v _ => (hsplit v).2.1)
  have hsum (U : Finset V) : (∑ v ∈ U, (left v : ℤ)) + (∑ v ∈ U, (right v : ℤ)) =
      G.deficit q U := by
    rw [← sum_add_distrib, deficit]
    apply sum_congr rfl
    intro v _
    rw [← Nat.cast_add, (hsplit v).1]
    exact Nat.cast_sub ((G.degree_le_maxDegree v).trans hd)
  have hgl := abs_le.mp hglobal
  rw [← hdiff univ] at hgl
  refine ⟨left, right, fun v => (hsplit v).1, fun v => (hsplit v).2.2.1,
    fun v => (hsplit v).2.2.2, ?_, ?_, ?_⟩
  · exact_mod_cast (show (∑ v : V, (left v : ℤ)) ≤ (∑ v : V, (right v : ℤ)) + 1 by omega)
  · exact_mod_cast (show (∑ v : V, (right v : ℤ)) ≤ (∑ v : V, (left v : ℤ)) + 1 by omega)
  · intro U _ hLow
    let B (t : V) := U.filter (fun v => P.componentRoot v = t)
    have hlocal (t : V) : 2 * ∑ v ∈ B t, (left v : ℤ) ≤ G.slack q (B t) ∧
        2 * ∑ v ∈ B t, (right v : ℤ) ≤ G.slack q (B t) := by
      refine G.parent_phases_small_component (P.even_small_slack_fibers hd hoc hLow t)
        (hsum (B t)) (hdiff (B t)) ?_
      exact hcomponent (B t) t (fun _ hv => (mem_filter.mp hv).2)
    have hall (g : V → ℕ) (h : ∀ t : V, 2 * ∑ v ∈ B t, (g v : ℤ) ≤ G.slack q (B t)) :
        2 * (∑ v ∈ U, g v) + 2 * (G.insideEdges U).card ≤ q * U.card := by
      have htotal : 2 * (∑ v ∈ U, (g v : ℤ)) ≤ G.slack q U := by
        rw [← P.sum_slack_fibers q U]
        conv_lhs => rw [← sum_fiberwise U P.componentRoot (fun v => (g v : ℤ)), mul_sum]
        exact sum_le_sum fun t _ => h t
      unfold slack at htotal
      zify
      linarith
    exact ⟨hall left fun t => (hlocal t).1, hall right fun t => (hlocal t).2⟩

end Stiebitz.Multigraph
