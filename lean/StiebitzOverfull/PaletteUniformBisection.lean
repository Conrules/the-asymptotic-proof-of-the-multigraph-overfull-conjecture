import StiebitzOverfull.PaletteBucketBisection

/-! From one repaired bisection, iterate on the literal colour buckets and
bundle counts, then apply the fixed-multiplicity lemma to physical leaves. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz

open PaletteRepair

/-- The one-split input of the manuscript's uniform-multiplicity proof.
Only the heavy-bundle margin at the current level is needed. -/
def UniformPaletteBisectionStep : Prop :=
  ∀ (β b : ℝ), 0 < β → β ≤ 1 → 0 < b → ∀ (L : ℕ), Odd L → 3 ≤ L →
  ∃ m₀ : ℕ, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (K : PaletteGeometry V) (q μ : ℕ) (P : V → Finset (Fin q)),
    m₀ ≤ K.scale → 0 < μ → G.maxMultiplicity ≤ μ → K.respects G.simpleSupport.Adj →
    K.hasWalks (G.heavyAdj β μ) b L → ∀ bound : ℝ, PaletteColourConditions P bound K →
    ∀ level : ℕ, 4 ≤ β * (μ : ℝ) / 2 ^ (level + 1) →
    ∀ (parent : Finset (Fin q)) (copies : Sym2 V → ℕ),
      ValidBisectionNode G.paletteBundleRow P ((K.scale : ℝ) ^ (2 / 3 : ℝ))
        (fun p => (G.paletteBundleCopies p).card) univ level parent copies →
      Nonempty (PaletteBisection G.paletteBundleRow P ((K.scale : ℝ) ^ (2 / 3 : ℝ)) parent copies)

/-- Take the largest dyadic fanout keeping average multiplicity at least M. -/
private theorem dyadic_leaf_depth (μ M : ℕ) (hM : 1 ≤ M) (hμ : M ≤ μ) :
    ∃ depth : ℕ, (M : ℝ) ≤ (μ : ℝ) / 2 ^ depth ∧ (μ : ℝ) / 2 ^ depth < 2 * M := by
  let can (d : ℕ) := M * 2 ^ d ≤ μ
  let depth := Nat.findGreatest can μ
  have hleft : can depth := Nat.findGreatest_spec (Nat.zero_le _) (by simpa [can] using hμ)
  have estimate (d : ℕ) : d + 1 ≤ 2 ^ d := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ]; omega
  have hright : μ < M * 2 ^ (depth + 1) := by
    by_contra! nope
    have hidx : depth + 1 ≤ μ := ((Nat.le_succ _).trans (estimate (depth + 1))).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < M)).trans nope)
    have hn : depth + 1 ≤ depth := Nat.le_findGreatest hidx (show can (depth + 1) from nope)
    omega
  have hp : 0 < (2 : ℝ) ^ depth := by positivity
  refine ⟨depth, (le_div_iff₀ hp).mpr ?_, (div_lt_iff₀ hp).mpr ?_⟩
  · exact_mod_cast hleft
  · rw [pow_succ] at hright
    have h : (μ : ℝ) < (M : ℝ) * ((2 : ℝ) ^ depth * 2) := by exact_mod_cast hright
    have heq : (2 * (M : ℝ)) * 2 ^ depth = M * (2 ^ depth * 2) := by ring
    rwa [heq]

private theorem sublinear_omission (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m →
      2 * (m : ℝ) ^ (2 / 3 : ℝ) ≤ η * m / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 / η) ^ (3 : ℕ))
  refine ⟨max 1 N, le_max_left .., fun m hm => ?_⟩
  have hR : ((4 / η) ^ (3 : ℕ) : ℝ) ≤ (m : ℝ) := hN.le.trans
    (by exact_mod_cast (le_max_right 1 N).trans hm)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hδ : (0 : ℝ) ≤ 4 / η := le_of_lt (div_pos (by norm_num) hη)
  have hpow := Real.rpow_le_rpow (pow_nonneg hδ _) hR (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ] at hpow
  norm_num at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow
    (Real.rpow_nonneg hm'.le (2 / 3 : ℝ))
  have hprod : (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) := by
    rw [← Real.rpow_add hm']
    norm_num
  rw [hprod, div_mul_eq_mul_div] at hmul
  linarith only [(div_le_iff₀ hη).mp hmul]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

namespace Multigraph

variable (G : Multigraph V E)

/-- Realize the leaf counts as actual edge subsets and transport each exact
fixed-multiplicity colouring through its disjoint colour bucket. -/
theorem exactPalette_of_valid_bisection_leaves {q cap heavyMu n₀ depth : ℕ}
    {β b η : ℝ} {L : ℕ} (P : V → Finset (Fin q)) (K : PaletteGeometry V)
    (bucket : BisectionLeaf depth → Finset (Fin q)) (count : BisectionLeaf depth → Sym2 V → ℕ)
    (colors : ∀ c : Fin q, ∃! i, c ∈ bucket i)
    (total : ∀ p, ∑ i, count i p = (G.paletteBundleCopies p).card)
    (hsize : n₀ ≤ K.scale) (hgeom : K.respects G.simpleSupport.Adj)
    (hw : K.hasWalks (G.heavyAdj β heavyMu) b L)
    (hcol : PaletteColourConditions P (η * K.scale) K)
    (deg : ∀ i v, ∑ p ∈ G.paletteBundleRow v, count i p = (layerPalette P (bucket i) v).card)
    (hcap : ∀ i u v, count i s(u, v) ≤ cap)
    (hsupport : ∀ i u v, G.heavyAdj β heavyMu u v → 0 < count i s(u, v))
    (homission : ∀ i v, ((layerOmissions P (bucket i) v).card : ℝ) ≤ η * K.scale)
    (fixed : ∀ {U F : Type} [Fintype U] [DecidableEq U] [Fintype F]
      (H : Multigraph U F) (J : PaletteGeometry U) (r : ℕ) (pal : U → Finset (Fin r)),
      H.maxMultiplicity ≤ cap → n₀ ≤ J.scale → J.respects H.simpleSupport.Adj →
      J.hasWalks H.simpleSupport.Adj b L → PaletteConditions H.degree pal J (η * J.scale) (η * J.scale) →
      H.ExactPaletteColourable pal) :
    G.ExactPaletteColourable P := by
  classical
  obtain ⟨layer, cover, split, _, degree, multiple⟩ := G.exists_paletteBundle_layers count total
  let parts (i : BisectionLeaf depth) : Finset E := univ.filter (fun e => layer e = i)
  let width (i : BisectionLeaf depth) := (bucket i).card
  let chart (i : BisectionLeaf depth) : ↥(bucket i) ≃ Fin (width i) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let emb (i : BisectionLeaf depth) : Fin (width i) ↪ Fin q :=
    (chart i).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have maps (i : BisectionLeaf depth) : univ.map (emb i) = bucket i := by
    ext c
    rw [mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact ((chart i).symm a).property
    · intro hc
      refine ⟨chart i ⟨c, hc⟩, mem_univ _, ?_⟩
      change ((chart i).symm (chart i ⟨c, hc⟩)).val = c
      rw [Equiv.symm_apply_apply]
  apply G.exactPalette_of_fixed_leaf_layers K P parts width emb cover split
    (fun v c _ => by
      obtain ⟨i, hi, _⟩ := colors c
      exact ⟨i, (maps i).symm ▸ hi⟩)
    (fun i j ne => by
      rw [maps i, maps j, disjoint_left]
      intro c hi hj
      obtain ⟨a, _, ha⟩ := colors c
      exact ne ((ha i hi).trans (ha j hj).symm))
    hsize hgeom hcol
  · intro i
    apply ((G.onEdges (parts i)).maxMultiplicity_le_iff cap).mpr
    intro u v
    rw [multiple]
    exact hcap i u v
  · intro i
    apply K.hasWalks_mono _ hw
    intro u v hp
    change 0 < (G.onEdges (parts i)).multiplicity u v
    rw [multiple]
    exact hsupport i u v hp
  · intro i v
    rw [degree, deg, ← card_map (emb i), map_restrictPalette, maps]
    rfl
  · intro i v
    have part : (layerOmissions P (bucket i) v).card + (layerPalette P (bucket i) v).card = width i := by
      let S := bucket i
      have filt : S.filter (fun c => c ∈ P v) = layerPalette P S v := by
        ext c
        simp [layerPalette, and_comm]
      have rest : S.filter (fun c => c ∉ P v) = layerOmissions P S v := by
        ext c
        simp [layerOmissions]
      have heq := card_filter_add_card_filter_not (s := S) (fun c => c ∈ P v)
      rw [filt, rest] at heq
      exact (Nat.add_comm _ _).trans heq
    have hpal : (restrictPalette (emb i) (P v)).card = (layerPalette P (bucket i) v).card := by
      rw [← card_map (emb i), map_restrictPalette, maps]
      rfl
    rw [hpal, ← part, Nat.add_sub_cancel]
    exact homission i v
  · exact fixed

end Multigraph

set_option maxHeartbeats 1700000 in
/-- Appendix A.3 uses one sufficiently large order for every multiplicity.
Every split is carried out at that order on the same original vertex set. -/
theorem uniformMultiplicityPalette_of_bisection
    (fixed : FixedMultiplicityPalette) (step : UniformPaletteBisectionStep) :
    UniformMultiplicityPalette := by
  intro β b hβ hβ1 hb L hodd hL
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / β)
  have hmass : 4 < β * (M : ℝ) := by linarith only [(div_lt_iff₀ hβ).mp hM]
  have hM4 : (4 : ℝ) < M := hmass.trans_le
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ1 (Nat.cast_nonneg M : (0 : ℝ) ≤ M))
  have hM1 : 1 ≤ M := by
    have h : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast h
  let cap := 2 * M + 3
  have capPos : 0 < cap := by dsimp [cap]; omega
  obtain ⟨ηF, nF, hηF, solve⟩ := fixed cap capPos b hb L hodd hL
  obtain ⟨nStep, oneSplit⟩ := step β b hβ hβ1 hb L hodd hL
  obtain ⟨nOm, _, omission⟩ := sublinear_omission ηF hηF
  let η := ηF / (4 * (M : ℝ))
  have h4M : (0 : ℝ) < 4 * M := by positivity
  have hη : 0 < η := div_pos hηF h4M
  have ratio : η * (2 * (M : ℝ)) = ηF / 2 := by
    dsimp only [η]
    field_simp
    norm_num
  have hηsmall : η ≤ ηF := by
    apply (div_le_iff₀ h4M).mpr
    nlinarith only [hηF, hM4]
  refine ⟨η, max nF (max nStep nOm), hη, ?_⟩
  intro V E _ _ _ G K q μ P hμ hcap large geom walks pal
  classical
  let edgeEq : DecidableEq E := Classical.decEq E
  have hnF := (le_max_left nF (max nStep nOm)).trans large
  have hnStep := (le_max_left nStep nOm).trans ((le_max_right nF (max nStep nOm)).trans large)
  have hnOm := (le_max_right nStep nOm).trans ((le_max_right nF (max nStep nOm)).trans large)
  let m : ℝ := K.scale
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have eps : 0 ≤ (m ^ (2 / 3 : ℝ)) := Real.rpow_nonneg hm _
  have hcol : PaletteColourConditions P (ηF * m) K := by
    have hl := mul_le_mul_of_nonneg_right hηsmall hm
    cases K with
    | ordinary =>
      intro i
      exact ⟨(pal.colour_limit i).1, (pal.colour_limit i).2.trans hl⟩
    | bipartite A =>
      intro i
      exact ⟨(pal.colour_limit i).1, (pal.colour_limit i).2.1.trans hl, (pal.colour_limit i).2.2.trans hl⟩
  by_cases hμM : μ < M
  · apply solve G K q P (hcap.trans (by dsimp [cap]; omega)) hnF geom
      (K.hasWalks_mono (G.support_of_heavy hβ hμ) walks)
    refine ⟨pal.size, fun v => (pal.vertex_limit v).trans ?_, hcol⟩
    have hμ' : (μ : ℝ) ≤ 2 * M := by exact_mod_cast (show μ ≤ 2*M by omega)
    have hratio : η * (μ : ℝ) ≤ ηF / 2 := by
      have h := mul_le_mul_of_nonneg_left hμ' hη.le
      exact h.trans_eq ratio
    exact mul_le_mul_of_nonneg_right (hratio.trans (by linarith)) hm
  obtain ⟨depth, depthLo, depthHi⟩ := dyadic_leaf_depth μ M hM1 (by omega)
  let original (p : Sym2 V) := (G.paletteBundleCopies p).card
  have hlevel (level : ℕ) (hl : level < depth) : 4 ≤ β * (μ : ℝ) / 2 ^ (level + 1) := by
    have hpow : (2 : ℝ) ^ (level + 1) ≤ 2 ^ depth := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hx := depthLo.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg μ)
      (by positivity : (0 : ℝ) < 2 ^ (level + 1)) hpow)
    have hh := mul_le_mul_of_nonneg_left hx hβ.le
    rw [← mul_div_assoc] at hh
    exact hmass.le.trans hh
  have root (v : V) : ∑ p ∈ G.paletteBundleRow v, original p = (layerPalette P univ v).card := by
    rw [← G.paletteBundle_total_degree v, layerPalette, inter_univ]
    exact (pal.size v).symm
  obtain ⟨bucket, counts, each, _, aggregate, good⟩ :=
    exists_palette_bisection_leaves G.paletteBundleRow P (m ^ (2 / 3 : ℝ)) eps original univ root depth
      (fun level hl => oneSplit G K q μ P hnStep hμ hcap geom walks _ pal.colour_limit level (hlevel level hl))
  have lower : β * (M : ℝ) ≤ β * (μ : ℝ) / 2 ^ depth := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left depthLo hβ.le
  apply G.exactPalette_of_valid_bisection_leaves (cap := cap) (heavyMu := μ) P K bucket counts
    (fun c => each c (mem_univ _)) aggregate hnF geom walks hcol (fun i => (good i).degree)
  · intro i u v
    have hc := (abs_le.mp ((good i).multiplicity_error s(u,v))).2
    change (counts i s(u,v) : ℝ) - (original s(u,v) : ℝ) / 2 ^ depth ≤ 3 at hc
    have hmul : (original s(u,v) : ℝ) ≤ μ := by
      dsimp only [original]
      rw [G.paletteBundleCopies_card]
      exact_mod_cast (G.maxMultiplicity_le_iff μ).mp hcap u v
    have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 2^depth from by positivity)
    have hfin : (counts i s(u,v) : ℝ) ≤ ((2 * M + 3 : ℕ) : ℝ) := by
      push_cast
      linarith only [hc, hdiv, depthHi]
    exact_mod_cast hfin
  · intro i u v he
    have h := (abs_le.mp ((good i).multiplicity_error s(u,v))).1
    change -3 ≤ (counts i s(u,v) : ℝ) - (original s(u,v) : ℝ) / 2 ^ depth at h
    have hmul : β * (μ : ℝ) ≤ original s(u,v) := by
      dsimp only [original]
      rw [G.paletteBundleCopies_card]
      exact he.2
    have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 2 ^ depth from by positivity)
    have pos : (0 : ℝ) < counts i s(u,v) := by linarith only [hmass, lower, hdiv, h]
    exact_mod_cast pos
  · intro i v
    have hnode := (good i).omission_error v
    have hbase : ((layerOmissions P univ v).card : ℝ) ≤ η * μ * m := by
      rw [layerOmissions, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]
      exact pal.vertex_limit v
    have hgrowth : (η * (μ : ℝ) * m) / 2 ^ depth ≤ ηF * m / 2 := by
      calc
        _ = η * ((μ : ℝ) / 2 ^ depth) * m := by ring
        _ ≤ η * (2 * (M : ℝ)) * m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left depthHi.le hη.le) hm
        _ = _ := by rw [ratio]; ring
    have hdiv := div_le_div_of_nonneg_right hbase (show (0 : ℝ) ≤ 2 ^ depth from by positivity)
    have hsum : ((layerOmissions P (bucket i) v).card : ℝ) ≤ ηF * m / 2 + ηF * m / 2 :=
      hnode.trans (add_le_add (hdiv.trans hgrowth) (omission K.scale hnOm))
    change ((layerOmissions P (bucket i) v).card : ℝ) ≤ ηF * m
    linarith only [hsum]
  · exact solve

#audit_mathlib_axioms Multigraph.exactPalette_of_valid_bisection_leaves
#audit_mathlib_axioms uniformMultiplicityPalette_of_bisection

end Stiebitz
