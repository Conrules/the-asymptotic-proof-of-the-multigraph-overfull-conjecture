import Upstream.PalettePathConcentration
import StiebitzOverfull.PaletteLayerBudget

/-! The initial allocation in Appendix A.2, on the manuscript's finite
uniform product of occupied layer sets and separate colour buckets. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace Stiebitz.PalettePathConcentration

open PalettePathSampling PaletteLayerSample

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

/-- Initial simple-layer degree, counted on the incident bundles. -/
noncomputable def allocationDegree {t : ℕ} {a : I → ℕ}
    (allocation : ∀ i, LayerChoice t (a i)) (row : Finset I) (j : Fin t) : ℕ :=
  (row.filter fun i => j ∈ (allocation i).occupied).card

/-- Initial palette size in a uniformly sampled colour bucket. -/
noncomputable def bucketPaletteSize {t : ℕ} {C : Type*} (bucket : C → Fin t)
    (palette : Finset C) (j : Fin t) : ℕ :=
  (palette.filter fun c => bucket c = j).card

/-- The manuscript's simultaneous path and initial degree estimates. The
path families may have different lengths or endpoint types. Their distinct
physical bundles are the supports, and each prescribed arrangement has
probability at least the product of the reciprocals of the layer count. -/
theorem exists_initial_layer_allocation {J : Type*} [Fintype J] {W : J → Type*}
    (t : ℕ) (_ht : 0 < t) (a : I → ℕ) (amax : ∀ i, a i ≤ t)
    (paths : ∀ j, Finset (W j)) (support : ∀ j, W j → Finset I)
    (requires : ∀ j, W j → I → Requirement t)
    (length : J → ℕ) (hsize : ∀ j w, w ∈ paths j → (support j w).card = length j)
    (valid : ∀ j w, w ∈ paths j → ∀ i ∈ support j w, (requires j w i).valid (a i))
    (row : V → Finset I) (threshold margin cap : J → ℝ)
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (marginPos : ∀ j, 0 < margin j) (capPos : ∀ j, 0 < cap j)
    (hmean : ∀ j, threshold j + margin j ≤ (paths j).card * ((1 : ℝ) / t) ^ length j)
    (hcap : ∀ j, (∑ i, patternInfluence (paths j) (support j) i ^ 2) ≤ cap j)
    (hrow : ∀ v, ((row v).card : ℝ) ≤ N)
    (budget : (∑ j, Real.exp (-2 * (margin j) ^ 2 / cap j)) +
      (2 * (Fintype.card (V × Fin t) : ℝ)) * Real.exp (-2 * ε ^ 2 / N) < 1) :
    ∃ allocation : ∀ i, LayerChoice t (a i),
      (∀ j, threshold j < (patternCount (paths j) (support j)
        (fun w i => (requires j w i).event) allocation : ℝ)) ∧
      ∀ v j, |(allocationDegree allocation (row v) j : ℝ) - (∑ i ∈ row v, (a i : ℝ)) / t| < ε := by
  let (i : I) : Nonempty (LayerChoice t (a i)) := LayerChoice.nonempty (amax i)
  let ν (i : I) := uniformMeasure (LayerChoice t (a i))
  let : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i => inferInstanceAs (IsProbabilityMeasure (uniformMeasure (LayerChoice t (a i))))
  let rows (v : V × Fin t) := row v.1
  let event (v : V × Fin t) (i : I) := (Requirement.present v.2).event (a := a i)
  have means (j : J) : threshold j + margin j ≤
      ∑ w ∈ paths j, ∏ i ∈ support j w, (ν i).real (requires j w i).event := by
    apply (hmean j).trans
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro w hw
    rw [← hsize j w hw, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i hi =>
      (requires j w i).measure_lower (valid j w hw i hi))
  obtain ⟨allocation, hpaths, hdegs⟩ := exists_patterns_and_rows ν paths support
    (fun j w i => (requires j w i).event) rows event threshold margin cap
    marginPos capPos hε hN hcap means (fun v => hrow v.1) budget
  refine ⟨allocation, hpaths, fun v j => ?_⟩
  have h := hdegs (v, j)
  have hc : coordinateCount (rows (v, j)) (event (v, j)) allocation = allocationDegree allocation (row v) j := by
    unfold coordinateCount allocationDegree rows
    apply congrArg Finset.card
    exact Finset.filter_congr fun _ _ => Iff.rfl
  rw [hc] at h
  simp only [rows, ν, event] at h
  simp_rw [present_measure (amax _)] at h
  rwa [← Finset.sum_div] at h

theorem exists_initial_colour_buckets {C : Type*} [Fintype C] [DecidableEq C]
    (t : ℕ) (ht : 0 < t) (palettes : V → Finset C) {ε N : ℝ}
    (hε : 0 < ε) (hN : 0 < N) (hrow : ∀ v, ((palettes v).card : ℝ) ≤ N)
    (budget : (2 * (Fintype.card (V × Fin t) : ℝ)) * Real.exp (-2 * ε ^ 2 / N) < 1) :
    ∃ bucket : C → Fin t, ∀ v j,
      |(bucketPaletteSize bucket (palettes v) j : ℝ) - ((palettes v).card : ℝ) / t| < ε := by
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let ν (_ : C) := uniformMeasure (Fin t)
  let rows (v : V × Fin t) := palettes v.1
  let event (v : V × Fin t) (_ : C) : Set (Fin t) := {v.2}
  have each (j : Fin t) : (uniformMeasure (Fin t)).real {j} = (1 : ℝ) / t := by
    rw [uniformMeasure_real]
    simp
  obtain ⟨bucket, _, h⟩ := exists_patterns_and_rows (J := Empty) (W := fun _ => Unit)
    ν (fun r => r.elim) (fun r => r.elim) (fun r => r.elim) rows event
    (fun r => r.elim) (fun r => r.elim) (fun r => r.elim)
    (fun r => r.elim) (fun r => r.elim) hε hN (fun r => r.elim) (fun r => r.elim)
    (fun v => hrow v.1) (by simpa using budget)
  refine ⟨bucket, fun v j => ?_⟩
  have h' := h (v, j)
  have hc : coordinateCount (rows (v, j)) (event (v, j)) bucket = bucketPaletteSize bucket (palettes v) j := by
    unfold coordinateCount bucketPaletteSize rows
    apply congrArg Finset.card
    ext c
    simp only [Finset.mem_filter]
    rfl
  rw [hc] at h'
  simp only [rows, ν, event] at h'
  simpa only [each, Finset.sum_const, nsmul_eq_mul, mul_one_div] using h'

#audit_mathlib_axioms exists_initial_layer_allocation
#audit_mathlib_axioms exists_initial_colour_buckets

open PaletteLayerBudget

/-- One uniform threshold works for all support families and palette data in
the fixed-multiplicity experiment. The length of a path with `n j` internal
positions is `n j + 1`. The two deviation estimates combine to the initial
deficit bound in display (1) of Appendix A.2. -/
theorem exists_initial_layers_for_large_m (t : ℕ) (ht : 0 < t)
    (γ testCap influenceCap paletteCap : ℝ)
    (hγ : 0 < γ) (htestCap : 0 ≤ testCap) (hInfluence : 0 < influenceCap) (hPalette : 0 < paletteCap) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ {J I V C : Type} [Fintype J] [Fintype I] [DecidableEq I] [Fintype V]
        [Fintype C] [DecidableEq C] {W : J → Type},
      ∀ (m : ℕ), m₀ ≤ m →
      ∀ (a : I → ℕ), (∀ i, a i ≤ t) →
      ∀ (paths : ∀ j, Finset (W j)) (support : ∀ j, W j → Finset I)
        (requires : ∀ j, W j → I → Requirement t) (n : J → ℕ),
        (∀ j, 0 < n j) →
        (∀ j w, w ∈ paths j → (support j w).card = n j + 1) →
        (∀ j w, w ∈ paths j → ∀ i ∈ support j w, (requires j w i).valid (a i)) →
        (∀ j, 2 * (γ * (m : ℝ) ^ n j) ≤ (paths j).card * ((1 : ℝ) / t) ^ (n j + 1)) →
        (∀ j, (∑ i, (patternInfluence (paths j) (support j) i)^2) ≤
          influenceCap * (m : ℝ) ^ (2 * n j - 1)) →
        (Fintype.card J : ℝ) ≤ testCap * (m : ℝ)^2 →
        Fintype.card V ≤ 2 * m →
      ∀ (row : V → Finset I) (palettes : V → Finset C),
        (∀ v, (row v).card ≤ 2 * m) →
        (∀ v, ((palettes v).card : ℝ) ≤ paletteCap * (m : ℝ)) →
        (∀ v, ∑ i ∈ row v, a i = (palettes v).card) →
      ∃ (allocation : ∀ i, LayerChoice t (a i)) (bucket : C → Fin t),
        (∀ j, γ * (m : ℝ) ^ n j < (patternCount (paths j) (support j)
          (fun w i => (requires j w i).event) allocation : ℝ)) ∧
        ∀ v j, |(allocationDegree allocation (row v) j : ℝ) -
          (bucketPaletteSize bucket (palettes v) j : ℝ)| < 2 * (m : ℝ) ^ (2 / 3 : ℝ) := by
  let c := 2 * γ^2 / influenceCap
  let d := min (1 : ℝ) (2 / paletteCap)
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  obtain ⟨m₀, h₀, enough⟩ := exists_large_union_budget testCap (4 * (t : ℝ)) c d hc hd
  refine ⟨m₀, h₀, ?_⟩
  intro J I V C _ _ _ _ _ _ W m hm a amax paths support requires n npos size valid means caps
    htests hV row palettes hrow hpal totals
  let M : ℝ := m
  have hM : 0 < M := by
    dsimp only [M]
    exact_mod_cast (show 0 < m from lt_of_lt_of_le (by omega) hm)
  let ε := M ^ (2 / 3 : ℝ)
  let p (j : J) := γ * M ^ n j
  let s (j : J) := influenceCap * M ^ (2 * n j - 1)
  have hε : 0 < ε := Real.rpow_pos_of_pos hM _
  have hp (j : J) : 0 < p j := by dsimp [p]; positivity
  have hs (j : J) : 0 < s j := by dsimp [s]; positivity
  have hrowTests : 2 * (Fintype.card (V × Fin t) : ℝ) ≤ (4 * (t : ℝ)) * M := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_right
      (show (Fintype.card V : ℝ) ≤ 2 * M by dsimp only [M]; exact_mod_cast hV) (Nat.cast_nonneg t)
    linarith only [h]
  have hrowsBudget (B : ℝ) (hB : 0 < B) (hdB : d ≤ 2 / B) :
      (2 * (Fintype.card (V × Fin t) : ℝ)) * Real.exp (-2 * ε^2 / (B * M)) ≤
        (4 * (t : ℝ)) * M * Real.exp (-d * M ^ (1 / 3 : ℝ)) := by
    rw [row_tail_exponent hM hB.ne']
    apply mul_le_mul hrowTests _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hdB) (Real.rpow_nonneg hM.le _)
  have hpathsBudget :
      (∑ j : J, Real.exp (-2 * (p j)^2 / s j)) ≤ testCap * M^2 * Real.exp (-c * M) := by
    have he (j : J) : -2 * (p j)^2 / s j = -c * M := path_tail_exponent hM hInfluence.ne' (npos j)
    simp_rw [he]
    simpa only [Finset.sum_const, nsmul_eq_mul, card_univ, M] using
      mul_le_mul_of_nonneg_right htests (Real.exp_pos (-c * M)).le
  have joint := enough m hm
  have hbudget :
      (∑ j : J, Real.exp (-2 * (p j)^2 / s j)) +
        (2 * (Fintype.card (V × Fin t) : ℝ)) * Real.exp (-2 * ε^2 / (2 * M)) < 1 := by
    have hd₁ : d ≤ 2 / (2 : ℝ) := by
      rw [div_self (by norm_num : (2 : ℝ) ≠ 0)]
      exact min_le_left _ _
    have h := hrowsBudget 2 (by norm_num) hd₁
    exact (add_le_add hpathsBudget h).trans_lt joint
  have hbucketBudget :
      (2 * (Fintype.card (V × Fin t) : ℝ)) * Real.exp (-2 * ε^2 / (paletteCap * M)) < 1 := by
    have h := hrowsBudget paletteCap hPalette (min_le_right _ _)
    have hn : 0 ≤ testCap * M^2 * Real.exp (-c * M) := by positivity
    linarith only [h, hn, joint]
  obtain ⟨allocation, hpaths, hdeg⟩ := exists_initial_layer_allocation t ht a amax paths support requires
    (fun j => n j + 1) size valid row p p s hε (by positivity) hp hs
    (fun j => by simpa only [two_mul] using means j) caps
    (fun v => by dsimp only [M]; exact_mod_cast hrow v) hbudget
  obtain ⟨bucket, hpalette⟩ := exists_initial_colour_buckets t ht palettes hε
    (show 0 < paletteCap * M by positivity) hpal hbucketBudget
  refine ⟨allocation, bucket, hpaths, fun v j => ?_⟩
  have eq : (∑ i ∈ row v, (a i : ℝ)) = (palettes v).card := by exact_mod_cast totals v
  have hdeg' := hdeg v j
  rw [eq] at hdeg'
  exact (abs_sub_le _ ((palettes v).card / (t : ℝ)) _).trans_lt (by
    have hpat := hpalette v j
    rw [abs_sub_comm] at hpat
    linarith only [hdeg', hpat])

#audit_mathlib_axioms exists_initial_layers_for_large_m

end Stiebitz.PalettePathConcentration
