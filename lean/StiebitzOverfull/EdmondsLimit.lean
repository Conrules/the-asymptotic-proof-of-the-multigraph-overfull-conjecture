import StiebitzOverfull.MatchingLaw
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

/-! Turn approximate decompositions with a bounded number of imperfect classes
    into a real probability law on perfect matchings. -/

open Finset Filter
open scoped BigOperators Classical Topology

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] (G : Multigraph V E)

/-- The edge marginals of a weight vector on perfect matchings. -/
noncomputable def lawMarginals (p : G.PerfectMatchings → ℝ) (e : E) : ℝ :=
  ∑ M, if e ∈ M.val then p M else 0

theorem continuous_lawMarginals : Continuous G.lawMarginals := by
  apply continuous_pi
  intro e
  change Continuous (fun p : G.PerfectMatchings → ℝ => ∑ M, if e ∈ M.val then p M else 0)
  apply continuous_finsetSum
  intro M _
  by_cases he : e ∈ M.val
  · simpa only [if_pos he] using (continuous_apply M : Continuous (fun p : G.PerfectMatchings → ℝ => p M))
  · simpa only [if_neg he] using (continuous_const : Continuous (fun _ : G.PerfectMatchings → ℝ => (0 : ℝ)))

private noncomputable def empirical {n : ℕ} (M : Fin n → G.PerfectMatchings) :
    G.PerfectMatchings → ℝ :=
  fun P => ((univ.filter (fun i => M i = P)).card : ℝ) / n

private theorem empirical_mem_simplex {n : ℕ} (hn : 0 < n) (M : Fin n → G.PerfectMatchings) :
    G.empirical M ∈ stdSimplex ℝ G.PerfectMatchings := by
  constructor
  · intro P
    unfold empirical
    positivity
  · have hcount : n = ∑ p : G.PerfectMatchings, (univ.filter (fun i => M i = p)).card := by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
          (t := (univ : Finset G.PerfectMatchings)) (f := M) (fun _ _ => Finset.mem_univ _))
    simp_rw [empirical, ← Finset.sum_div, ← Nat.cast_sum, ← hcount]
    exact div_self (by exact_mod_cast hn.ne')

private theorem empirical_marginals {n : ℕ} (M : Fin n → G.PerfectMatchings) (e : E) :
    G.lawMarginals (G.empirical M) e = ((univ.filter (fun i => e ∈ (M i).val)).card : ℝ) / n := by
  classical
  let S := univ.filter (fun i => e ∈ (M i).val)
  have hs : S.card = ∑ p : G.PerfectMatchings,
      (S.filter (fun i => M i = p)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hf (p : G.PerfectMatchings) :
      (S.filter (fun i => M i = p)).card =
        if e ∈ p.val then (univ.filter (fun i => M i = p)).card else 0 := by
    by_cases hp : e ∈ p.val
    · have h : S.filter (fun i => M i = p) = (univ.filter (fun i => M i = p)) := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun he => ⟨by rw [he]; exact hp, he⟩⟩
      simp [h,hp]
    · have h : S.filter (fun i => M i = p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h := (Finset.mem_filter.mp hi).1
        have he := (Finset.mem_filter.mp hi).2
        exact hp (he ▸ (Finset.mem_filter.mp h).2)
      simp [h,hp]
  rw [lawMarginals, ← show S.card = (univ.filter (fun i => e ∈ (M i).val)).card from rfl,
    hs,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [hf]
  by_cases hp : e ∈ p.val <;> simp [empirical,hp]

omit [Fintype E] in
private theorem replacement_counts {n : ℕ} (A T : Fin n → Finset E) (B : Finset (Fin n))
    (h : ∀ i, i ∉ B → A i = T i) (e : E) :
    let a := (univ.filter (fun i => e ∈ A i)).card
    let t := (univ.filter (fun i => e ∈ T i)).card
    t ≤ a+B.card ∧ a ≤ t+B.card := by
  classical
  let U := univ.filter (fun i => e ∈ A i)
  let W := univ.filter (fun i => e ∈ T i)
  have hw : W ⊆ U ∪ B := by
    intro i hi
    by_cases hb : i ∈ B
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (h i hb).symm ▸ (Finset.mem_filter.mp hi).2⟩)
  have hu : U ⊆ W ∪ B := by
    intro i hi
    by_cases hb : i ∈ B
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (h i hb) ▸ (Finset.mem_filter.mp hi).2⟩)
  exact ⟨(Finset.card_le_card hw).trans (Finset.card_union_le U B),
    (Finset.card_le_card hu).trans (Finset.card_union_le W B)⟩

private theorem floor_approx_bound (x : ℝ) (hx : 0 ≤ x) (k n B : ℕ)
    (h₁ : n ≤ ⌊(k : ℝ) * x⌋₊ + B)
    (h₂ : ⌊(k : ℝ) * x⌋₊ ≤ n + B) :
    |(n : ℝ) / ((k : ℝ)+1) - x| ≤ ((B : ℝ)+1+x) / ((k : ℝ)+1) := by
  have hk : 0 < (k : ℝ)+1 := by positivity
  have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) hx)
  have hF := Nat.lt_floor_add_one ((k : ℝ) * x)
  have h₁' : (n : ℝ) ≤ (⌊(k : ℝ) * x⌋₊ : ℝ) + B := by exact_mod_cast h₁
  have h₂' : (⌊(k : ℝ) * x⌋₊ : ℝ) ≤ (n : ℝ) + B := by exact_mod_cast h₂
  rw [show (n : ℝ) / ((k : ℝ)+1) - x =
      ((n : ℝ) - ((k : ℝ)+1)*x) / ((k : ℝ)+1) by field_simp]
  rw [abs_div,abs_of_pos hk]
  apply div_le_div_of_nonneg_right _ hk.le
  apply abs_le.mpr
  constructor <;> linarith

/-- A bounded number of imperfect classes in every scaled colouring can be discarded in
    the limit. The resulting exact marginal vector is realized by a law on perfect matchings. -/
theorem matchingLaw_of_floor_classes (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (B : ℕ)
    (h : ∀ k : ℕ, ∃ M : Fin (k+1) → Finset E,
      (univ.filter (fun i => ¬ G.PerfectMatching (M i))).card ≤ B ∧
      ∀ e, (univ.filter (fun i => e ∈ M i)).card = ⌊(k : ℝ) * x e⌋₊) :
    G.MatchingLaw x := by
  classical
  choose M hbad hcount using h
  have hgood : ∃ i : Fin (B+1), G.PerfectMatching (M B i) := by
    by_contra! hnone
    have hfull : (univ.filter (fun i => ¬ G.PerfectMatching (M B i))) = univ := by
      ext i
      simp [hnone i]
    have hb := hbad B
    rw [hfull,Finset.card_univ,Fintype.card_fin] at hb
    omega
  obtain ⟨j,hj⟩ := hgood
  let dummy : G.PerfectMatchings := ⟨M B j,hj⟩
  let T : ∀ k : ℕ, Fin (k+1) → G.PerfectMatchings := fun k i =>
    if hi : G.PerfectMatching (M k i) then ⟨M k i,hi⟩ else dummy
  let Y (k : ℕ) : E → ℝ := G.lawMarginals (G.empirical (T k))
  have hclosed : IsClosed (G.lawMarginals '' stdSimplex ℝ G.PerfectMatchings) :=
    ((isCompact_stdSimplex ℝ G.PerfectMatchings).image G.continuous_lawMarginals).isClosed
  have hmem (k : ℕ) : Y k ∈ G.lawMarginals '' stdSimplex ℝ G.PerfectMatchings :=
    ⟨G.empirical (T k), G.empirical_mem_simplex (by omega) (T k), rfl⟩
  have hY : Tendsto Y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro e
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h_inv : Tendsto (fun k : ℕ => (((k : ℝ)+1))⁻¹) atTop (𝓝 0) := by
      have hsucc : Tendsto (fun k : ℕ => k+1) atTop atTop :=
        tendsto_atTop_atTop.mpr (fun n => ⟨n, fun k hk => by omega⟩)
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hsucc)
    have h_err : Tendsto (fun k : ℕ => ((B : ℝ)+1+x e) / ((k : ℝ)+1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using h_inv.const_mul ((B : ℝ)+1+x e)
    apply squeeze_zero (fun _ => dist_nonneg) _ h_err
    intro k
    let D := univ.filter (fun i => ¬ G.PerfectMatching (M k i))
    have hD : D.card ≤ B := hbad k
    have ha (i : Fin (k+1)) (hi : i ∉ D) :
        M k i = (T k i).val := by
      have hp : G.PerfectMatching (M k i) := by simpa [D] using hi
      simp [T,hp]
    have hc := replacement_counts (M k) (fun i => (T k i).val) D ha e
    dsimp only at hc
    have hbound := floor_approx_bound (x e) (hx e) k
      ((univ.filter (fun i => e ∈ (T k i).val)).card) B
      (by rw [hcount k e] at hc; omega) (by rw [hcount k e] at hc; omega)
    change dist (G.lawMarginals (G.empirical (T k)) e) (x e) ≤ _
    rw [G.empirical_marginals, Real.dist_eq, Nat.cast_add, Nat.cast_one]
    exact hbound
  have he := hclosed.mem_of_tendsto hY (Eventually.of_forall hmem)
  obtain ⟨p,hp,he⟩ := he
  exact ⟨p,hp.1,hp.2,fun e => congrFun he e⟩

end Stiebitz.Multigraph

