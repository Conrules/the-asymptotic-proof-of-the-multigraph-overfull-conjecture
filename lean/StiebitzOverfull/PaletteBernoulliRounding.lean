import StiebitzOverfull.PaletteFractionalRounding
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-! Independent Bernoulli rounding of the fractional coordinates, using Hoeffding. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory

namespace Stiebitz.PaletteFractional

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

private theorem subgaussian_widen {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c d : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hc : c ≤ d) :
    HasSubgaussianMGF X d μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans <| Real.exp_le_exp.mpr (by
    have h' : (c : ℝ) ≤ (d : ℝ) := hc
    gcongr)

omit [DecidableEq I] in
private theorem subgaussian_bernoulli_product (z : I → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc 0 1) :
    let ν : I → Measure Bool := fun i => bernoulliMeasure true false ⟨z i,hz i⟩
    let μ : Measure (I → Bool) := Measure.pi ν
    let X := fun (i : I) (ω : I → Bool) => (if ω i then (1 : ℝ) else 0) - z i
    iIndepFun X μ ∧ ∀ i, HasSubgaussianMGF (X i) (1/4) μ := by
  classical
  let ν : I → Measure Bool := fun i => bernoulliMeasure true false ⟨z i,hz i⟩
  let μ : Measure (I → Bool) := Measure.pi ν
  let f (i : I) (b : Bool) := (if b then (1 : ℝ) else 0) - z i
  let X (i : I) (ω : I → Bool) := f i (ω i)
  change iIndepFun X μ ∧ ∀ i, HasSubgaussianMGF (X i) (1/4) μ
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false ⟨z i,hz i⟩))
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ν))
  have hmeas (i : I) : Measurable (f i) := Measurable.of_discrete
  refine ⟨iIndepFun_pi (fun i => (hmeas i).aemeasurable), ?_⟩
  intro i
  have hm : AEMeasurable (X i) μ :=
    ((hmeas i).comp (measurable_pi_apply i)).aemeasurable
  have hb : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-z i) (1-z i) := ae_of_all _ fun ω => by
    have h := hz i
    change 0 ≤ z i ∧ z i ≤ 1 at h
    cases hω : ω i <;> simp [X, f, hω, Set.mem_Icc]
  have he : (∫ ω, X i ω ∂μ) = 0 := by
    change (∫ ω : I → Bool, f i (ω i) ∂Measure.pi ν) = 0
    rw [integral_comp_eval (hmeas i).aestronglyMeasurable]
    change (∫ b, f i b ∂bernoulliMeasure true false ⟨z i,hz i⟩) = 0
    rw [integral_bernoulliMeasure]
    simp [f, smul_eq_mul]
    ring
  have hG := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb he
  rw [show (1-z i) - -z i = 1 by ring] at hG
  convert hG using 1
  norm_num

/-- The finite Bernoulli rounding step. A successful outcome exists whenever the
    union bound for the two tails of all rows is strictly smaller than one. -/
theorem exists_binary_rounding_per_row (z : I → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (S : J → Finset I) (N : ℕ) (hN : ∀ j, (S j ∩ fractional z).card ≤ N) {ε : ℝ}
    (hε : 0 < ε)
    (hbound : (2 * Fintype.card J : ℝ) * Real.exp (-ε^2 / (2 * ((N : ℝ) / 4))) < 1) :
    ∃ B : Finset I, (∀ i, z i = 0 → i ∉ B) ∧ (∀ i, z i = 1 → i ∈ B) ∧
      ∀ j, |((S j ∩ B).card : ℝ) - ∑ i ∈ S j, z i| < ε := by
  classical
  let ν : I → Measure Bool := fun i => bernoulliMeasure true false ⟨z i,hz i⟩
  let μ : Measure (I → Bool) := Measure.pi ν
  let X := fun (i : I) (ω : I → Bool) => (if ω i then (1 : ℝ) else 0) - z i
  let K := fun j => S j ∩ fractional z
  let Z := fun j ω => ∑ i ∈ K j, X i ω
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false ⟨z i,hz i⟩))
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ν))
  have hIndependent : iIndepFun X μ ∧ ∀ i, HasSubgaussianMGF (X i) (1/4) μ :=
    subgaussian_bernoulli_product z hz
  have hG (j : J) : HasSubgaussianMGF (Z j) ((N : ℝ≥0)/4) μ := by
    have h := HasSubgaussianMGF.sum_of_iIndepFun (s := K j) hIndependent.1
      (fun i _ => hIndependent.2 i)
    refine subgaussian_widen h ?_
    have hk : (K j).card ≤ N := hN j
    calc
      _ = ((K j).card : ℝ≥0) / 4 := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num)
  let fail := fun j : J × Bool => {ω : I → Bool | ε ≤ if j.2 then Z j.1 ω else -Z j.1 ω}
  let each := Real.exp (-ε^2 / (2 * ((N : ℝ) / 4)))
  have htail (j : J × Bool) : μ.real (fail j) ≤ each := by
    rcases j with ⟨j,b⟩
    cases b
    · have h := ((hG j).neg).measure_ge_le hε.le
      simpa [fail, each] using h
    · have h := (hG j).measure_ge_le hε.le
      simpa [fail, each] using h
  have htotal : μ.real (⋃ j, fail j) < 1 :=
    (calc
      _ ≤ ∑ j, μ.real (fail j) := measureReal_iUnion_fintype_le fail
      _ ≤ ∑ _j : J × Bool, each := Finset.sum_le_sum (fun j _ => htail j)
      _ = (2 * Fintype.card J : ℝ) * each := by
        simp [Fintype.card_prod, mul_assoc, mul_comm]).trans_lt hbound
  have hexists : ∃ ω, ω ∉ ⋃ j, fail j := by
    by_contra! h
    have he := Set.eq_univ_of_forall h
    rw [he] at htotal
    simp at htotal
  obtain ⟨ω,hω⟩ := hexists
  let y := fun i => if i ∈ fractional z then (if ω i then (1 : ℝ) else 0) else z i
  have hy (i : I) : y i = 0 ∨ y i = 1 := by
    by_cases hi : i ∈ fractional z
    · simp only [y, if_pos hi]
      cases ω i <;> simp
    · have hf : ¬ (0 < z i ∧ z i < 1) := fun h => hi ((mem_fractional z i).mpr h)
      have hz' := hz i
      change 0 ≤ z i ∧ z i ≤ 1 at hz'
      simp only [y, hi, if_false]
      by_contra! h
      exact hf ⟨lt_of_le_of_ne hz'.1 (Ne.symm h.1), lt_of_le_of_ne hz'.2 h.2⟩
  let B := univ.filter (fun i => y i = 1)
  have hynonfractional (i : I) (hi : z i = 0 ∨ z i = 1) : y i = z i := by
    have hnot : i ∉ fractional z := by
      rcases hi with h | h <;> simp [h]
    simp only [y, if_neg hnot]
  refine ⟨B,?_,?_,?_⟩
  · intro i hi
    simp [B, hynonfractional i (Or.inl hi), hi]
  · intro i hi
    simp [B, hynonfractional i (Or.inr hi), hi]
  intro j
  have hcount : (((S j ∩ B).card : ℝ)) = ∑ i ∈ S j, y i := by
    have hset : S j ∩ B = (S j).filter (fun i => y i = 1) := by
      ext i
      simp [B]
    rw [hset, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases hy i with h | h <;> norm_num [h]
  have hdifference : (∑ i ∈ S j, y i) - (∑ i ∈ S j, z i) = Z j ω := by
    have hpoint (i : I) : y i - z i = if i ∈ fractional z then X i ω else 0 := by
      by_cases h : i ∈ fractional z
      · simp only [y, X, if_pos h]
      · simp only [y, if_neg h, sub_self]
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpoint]
    rw [← Finset.sum_filter]
    have he : (S j).filter (· ∈ fractional z) = K j := by
      ext i
      simp [K]
    rw [he]
  rw [hcount, hdifference]
  have hpos : ¬ ε ≤ Z j ω := fun h => hω (Set.mem_iUnion.mpr ⟨(j,true),h⟩)
  have hneg : ¬ ε ≤ -Z j ω := fun h => hω (Set.mem_iUnion.mpr ⟨(j,false),h⟩)
  exact abs_lt.mpr ⟨by linarith, lt_of_not_ge hpos⟩

theorem exists_binary_rounding (z : I → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (S : J → Finset I) (N : ℕ) (hN : (fractional z).card ≤ N) {ε : ℝ}
    (hε : 0 < ε)
    (hbound : (2 * Fintype.card J : ℝ) * Real.exp (-ε^2 / (2 * ((N : ℝ) / 4))) < 1) :
    ∃ B : Finset I, ∀ j, |((S j ∩ B).card : ℝ) - ∑ i ∈ S j, z i| < ε := by
  obtain ⟨B,_,_,hB⟩ := exists_binary_rounding_per_row z hz S N
    (fun _ => (Finset.card_le_card Finset.inter_subset_right).trans hN) hε hbound
  exact ⟨B,hB⟩

/-- An explicit sufficient scale for a union bound with at most 4m rows and 4m
    random coordinates, at the manuscript's error m^(2/3). -/
theorem rounding_union_bound (m r : ℕ) (hm : 10^12 ≤ m) (hr : r ≤ 4*m) :
    (2 * (r : ℝ)) * Real.exp (-((m : ℝ) ^ (2/3 : ℝ))^2 / (2 * ((4*m : ℕ) / 4 : ℝ))) < 1 := by
  let u := (m : ℝ) ^ (1/3 : ℝ)
  let t := u / 2
  have hmR : (10^12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by linarith) _
  have hu3 : u^3 = (m : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg m) (1/3 : ℝ) 3]
    norm_num
  have heu : (m : ℝ) ^ (2/3 : ℝ) = u^2 := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg m) (1/3 : ℝ) 2]
    norm_num
  have ht : 1536 < t := by
    by_contra! h
    have hh : u ≤ 3072 := by dsimp [t] at h; linarith
    have hc := pow_le_pow_left₀ hu0.le hh 3
    rw [hu3] at hc
    norm_num at hc
    linarith
  have hExp : 8 * (m : ℝ) < Real.exp t := by
    have hExp := Real.pow_div_factorial_le_exp t (show 0 ≤ t by linarith) 4
    norm_num [Nat.factorial] at hExp
    have hM : 8 * (m : ℝ) = 64 * t^3 := by rw [← hu3]; dsimp [t]; ring
    have hT : 0 < t^3 := pow_pos (by linarith) _
    rw [hM]
    exact (show 64 * t^3 < t^4 / 24 by nlinarith [mul_pos hT (sub_pos.mpr ht)]).trans_le hExp
  have harg : -((m : ℝ) ^ (2/3 : ℝ))^2 / (2 * ((4*m : ℕ) / 4 : ℝ)) = -t := by
    push_cast
    rw [heu, ← hu3]
    dsimp [t]
    field_simp [hu0.ne']
  rw [harg,Real.exp_neg,← div_eq_mul_inv]
  apply (div_lt_one (Real.exp_pos _)).mpr
  have hrR : (r : ℝ) ≤ 4*m := by exact_mod_cast hr
  exact (show 2 * (r : ℝ) ≤ 8 * (m : ℝ) by linarith).trans_lt hExp

private theorem complement_error (S B : Finset I) {ε : ℝ}
    (h : |((S ∩ B).card : ℝ) - (S.card : ℝ)/2| < ε) :
    |((S ∩ Bᶜ).card : ℝ) - (S.card : ℝ)/2| < ε := by
  have he : ((S ∩ Bᶜ).card : ℝ) + ((S ∩ B).card : ℝ) = S.card := by
    have hh := Finset.card_filter_add_card_filter_not (· ∈ B) (s := S)
    have hs : S.filter (· ∈ B) = S ∩ B := by ext i; simp
    have hc : S.filter (· ∉ B) = S ∩ Bᶜ := by ext i; simp
    rw [hs,hc,add_comm] at hh
    exact_mod_cast hh
  rw [show ((S ∩ Bᶜ).card : ℝ) - (S.card : ℝ)/2 =
    -(((S ∩ B).card : ℝ) - (S.card : ℝ)/2) by linarith, abs_neg]
  exact h

/-- Both children have palette and omission errors at most the stated rounding scale. -/
theorem exists_balanced_palette_split (P : J → Finset I) (m : ℕ)
    (hm : 10^12 ≤ m) (hV : Fintype.card J ≤ 2*m) :
    ∃ B : Finset I, ∀ j, let ε := (m : ℝ) ^ (2/3 : ℝ)
      |((P j ∩ B).card : ℝ) - ((P j).card : ℝ)/2| < ε ∧
      |((P j ∩ Bᶜ).card : ℝ) - ((P j).card : ℝ)/2| < ε ∧
      |(((P j)ᶜ ∩ B).card : ℝ) - (((P j)ᶜ).card : ℝ)/2| < ε ∧
      |(((P j)ᶜ ∩ Bᶜ).card : ℝ) - (((P j)ᶜ).card : ℝ)/2| < ε := by
  classical
  obtain ⟨z,hz,hrow,hfrac⟩ := half_palettes P
  let S := fun a : J × Bool => if a.2 then P a.1 else (P a.1)ᶜ
  let ε := (m : ℝ) ^ (2/3 : ℝ)
  have hε : 0 < ε := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have hR : Fintype.card (J × Bool) ≤ 4*m := by
    simp only [Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨B,hB⟩ := exists_binary_rounding z hz S (4*m) (by omega) hε
    (rounding_union_bound m _ hm hR)
  refine ⟨B, fun j => ?_⟩
  have h₁ := hB (j,true)
  have h₂ := hB (j,false)
  change |((P j ∩ B).card : ℝ) - ∑ i ∈ P j, z i| < ε at h₁
  change |(((P j)ᶜ ∩ B).card : ℝ) - ∑ i ∈ (P j)ᶜ, z i| < ε at h₂
  rw [(hrow j).1] at h₁
  rw [show (P j)ᶜ = univ \ P j by rfl, (hrow j).2] at h₂
  exact ⟨h₁,complement_error _ _ h₁,h₂,complement_error _ _ h₂⟩

end Stiebitz.PaletteFractional

