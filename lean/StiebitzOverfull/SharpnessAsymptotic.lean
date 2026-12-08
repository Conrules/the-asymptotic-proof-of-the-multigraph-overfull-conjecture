import StiebitzOverfull.SharpnessGeneral

/-! The two families have limiting degree coefficients 1/5 and 1/4. -/

open Filter
open scoped Topology

namespace Stiebitz.Petersen

private theorem ratio_limit (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (n : ℝ) / (a * n + b)) atTop (𝓝 a⁻¹) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun n : ℕ => a + b * (n : ℝ)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := b)).mul ht)
  refine (hf.inv₀ ha.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₁ : 0 < a + b * (n : ℝ)⁻¹ := add_pos_of_pos_of_nonneg ha (mul_nonneg hb (inv_nonneg.mpr hn'.le))
  have h₂ : 0 < a * n + b := add_pos_of_pos_of_nonneg (mul_pos ha hn') hb
  field_simp [hn'.ne', h₁.ne', h₂.ne']

private theorem odd_indices_tendsto : Tendsto (fun t : ℕ => 2*t+3) atTop atTop :=
  tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)

/-- The exact regular witness ratio along odd orders. -/
theorem regular_ratio_limit : Tendsto (fun t : ℕ =>
    ((2*t+3 : ℕ) : ℝ) / (5 * ((2*t+3 : ℕ) : ℝ) + 5)) atTop (𝓝 (1 / 5)) := by
  simpa [one_div, Function.comp_def] using
    (ratio_limit 5 5 (by norm_num) (by norm_num)).comp odd_indices_tendsto

/-- The exact general witness ratio along odd orders. -/
theorem general_ratio_limit : Tendsto (fun t : ℕ =>
    ((2*t+3 : ℕ) : ℝ) / (4 * ((2*t+3 : ℕ) : ℝ) + 5)) atTop (𝓝 (1 / 4)) := by
  simpa [one_div, Function.comp_def] using
    (ratio_limit 4 5 (by norm_num) (by norm_num)).comp odd_indices_tendsto

set_option maxHeartbeats 0 in
theorem regular_graph_ratio (μ s : ℕ) (hμ : 0 < μ) (hs : Odd s) (hs3 : 3 ≤ s) :
    let G := (expansion μ s true hμ hs hs3).graph
    (G.maxDegree : ℝ) / ((G.maxMultiplicity : ℝ) * (G.order : ℝ)) = (s : ℝ) / (5*s+5) := by
  dsimp only
  obtain ⟨hn,_,hd,hm,_,_⟩ := regular_sharpness_example μ s hμ hs hs3
  rw [hn, hd, hm]
  push_cast
  exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.ne_of_gt hμ))

set_option maxHeartbeats 0 in
theorem general_graph_ratio (μ s : ℕ) (hμ : 0 < μ) (hs : Odd s) (hs3 : 3 ≤ s) :
    let G := generalExample μ s hμ hs hs3
    (G.maxDegree : ℝ) / ((G.maxMultiplicity : ℝ) * (G.order : ℝ)) = (s : ℝ) / (4*s+5) := by
  dsimp only
  obtain ⟨hn,hd,hm,_,_⟩ := general_sharpness_example μ s hμ hs hs3
  rw [hn, hd, hm]
  push_cast
  exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.ne_of_gt hμ))

private theorem odd_index (t : ℕ) : Odd (2*t+3) := ⟨t+1, by omega⟩
private theorem index_ge_three (t : ℕ) : 3 ≤ 2*t+3 := by omega

/-- The normalized maximum degrees of the actual regular witnesses tend to one fifth. -/
theorem regular_graph_ratios_tendsto (μ : ℕ) (hμ : 0 < μ) :
    Tendsto (fun t : ℕ =>
      let G := (expansion μ (2*t+3) true hμ (odd_index t) (index_ge_three t)).graph
      (G.maxDegree : ℝ) / ((G.maxMultiplicity : ℝ) * (G.order : ℝ))) atTop (𝓝 (1/5)) :=
  regular_ratio_limit.congr (fun t => (regular_graph_ratio μ _ hμ (odd_index t) (index_ge_three t)).symm)

/-- The normalized maximum degrees of the actual nonregular witnesses tend to one fourth. -/
theorem general_graph_ratios_tendsto (μ : ℕ) (hμ : 0 < μ) :
    Tendsto (fun t : ℕ =>
      let G := generalExample μ (2*t+3) hμ (odd_index t) (index_ge_three t)
      (G.maxDegree : ℝ) / ((G.maxMultiplicity : ℝ) * (G.order : ℝ))) atTop (𝓝 (1/4)) :=
  general_ratio_limit.congr (fun t => (general_graph_ratio μ _ hμ (odd_index t) (index_ge_three t)).symm)

private theorem select_odd (a M : ℕ) (ha : 0 < a) (c : ℝ) (hc : c < 1 / (a : ℝ)) :
    ∃ s : ℕ, Odd s ∧ 3 ≤ s ∧ M ≤ s ∧
      c * (((a*s+5 : ℕ) : ℝ)) < (s : ℝ) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  let δ : ℝ := 1 - (a : ℝ) * c
  have hδ : 0 < δ := by
    have h := (lt_div_iff₀ ha').mp hc
    dsimp [δ]
    nlinarith
  obtain ⟨t, ht⟩ := exists_nat_gt ((5 * c) / δ)
  let s := 2 * (t+M+1) + 1
  refine ⟨s, ⟨t+M+1,rfl⟩, by dsimp [s]; omega, by dsimp [s]; omega, ?_⟩
  have hts : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show t ≤ s by dsimp [s]; omega)
  have hug := (div_lt_iff₀ hδ).mp (ht.trans_le hts)
  dsimp [δ] at hug
  push_cast
  nlinarith

set_option maxHeartbeats 0 in
/-- Every smaller real coefficient fails at arbitrarily large orders for each fixed
    positive multiplicity, already on regular graphs. -/
theorem regular_coefficient_sharp (μ M : ℕ) (hμ : 0 < μ) {c : ℝ} (hc : c < 1/5) :
    ∃ s : ℕ, ∃ hs : Odd s, ∃ hs3 : 3 ≤ s,
      let G := (expansion μ s true hμ hs hs3).graph
      M ≤ G.order ∧ G.maxMultiplicity = μ ∧ G.Regular G.maxDegree ∧
      c * (G.maxMultiplicity : ℝ) * (G.order : ℝ) < (G.maxDegree : ℝ) ∧
      G.OddCapacity G.maxDegree ∧ ¬ G.EdgeColorable G.maxDegree := by
  obtain ⟨s,hs,hs3,hm,hineq⟩ := select_odd 5 M (by decide) c (by norm_num; exact hc)
  refine ⟨s,hs,hs3,?_⟩
  let G := (expansion μ s true hμ hs hs3).graph
  obtain ⟨horder,hreg,hdegree,hmult,hcap,_⟩ := regular_sharpness_example μ s hμ hs hs3
  change M ≤ G.order ∧ G.maxMultiplicity = μ ∧ G.Regular G.maxDegree ∧
    c * (G.maxMultiplicity : ℝ) * (G.order : ℝ) < (G.maxDegree : ℝ) ∧
    G.OddCapacity G.maxDegree ∧ ¬ G.EdgeColorable G.maxDegree
  rw [hdegree]
  refine ⟨by rw [horder]; omega, hmult, hreg, ?_, hcap, expansion_not_colorable μ s true hμ hs hs3⟩
  rw [hmult,horder]
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  push_cast
  push_cast at hineq
  nlinarith [mul_lt_mul_of_pos_left hineq hμ']

set_option maxHeartbeats 0 in
/-- Every smaller real coefficient fails at arbitrarily large orders for each fixed
    positive multiplicity in the general theorem. -/
theorem general_coefficient_sharp (μ M : ℕ) (hμ : 0 < μ) {c : ℝ} (hc : c < 1/4) :
    ∃ s : ℕ, ∃ hs : Odd s, ∃ hs3 : 3 ≤ s,
      let G := generalExample μ s hμ hs hs3
      M ≤ G.order ∧ G.maxMultiplicity = μ ∧
      c * (G.maxMultiplicity : ℝ) * (G.order : ℝ) < (G.maxDegree : ℝ) ∧
      G.OddCapacity G.maxDegree ∧ ¬ G.EdgeColorable G.maxDegree := by
  obtain ⟨s,hs,hs3,hm,hineq⟩ := select_odd 4 M (by decide) c (by norm_num; exact hc)
  refine ⟨s,hs,hs3,?_⟩
  let G := generalExample μ s hμ hs hs3
  obtain ⟨horder,hdegree,hmult,hcap,hχ⟩ := general_sharpness_example μ s hμ hs hs3
  change M ≤ G.order ∧ G.maxMultiplicity = μ ∧
    c * (G.maxMultiplicity : ℝ) * (G.order : ℝ) < (G.maxDegree : ℝ) ∧
    G.OddCapacity G.maxDegree ∧ ¬ G.EdgeColorable G.maxDegree
  rw [hdegree]
  refine ⟨by rw [horder]; omega, hmult, ?_, hcap, ?_⟩
  · rw [hmult,horder]
    have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
    push_cast
    push_cast at hineq
    nlinarith [mul_lt_mul_of_pos_left hineq hμ']
  · intro hc
    have h := G.edgeColorable_iff_chromaticIndex_le.mp hc
    have hχ' : G.chromaticIndex = μ*s+1 := hχ
    rw [hχ'] at h
    exact Nat.not_succ_le_self _ h

end Stiebitz.Petersen

