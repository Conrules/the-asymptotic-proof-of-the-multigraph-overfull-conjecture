import Upstream.PaletteFixedGraph
import Upstream.CFSSimplePaletteProof
import StiebitzOverfull.PaletteScheduledTransfer
import StiebitzOverfull.PaletteBundleBalance

/-! Appendix A.2 in its original sequence: initial random simple layers,
degree repair with a common buffer, surviving odd paths, and the cited
simple-graph palette theorem on each repaired layer. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz

open PaletteRepair PalettePathCounting PalettePathConcentration PaletteLayerSample

set_option maxHeartbeats 2200000 in
theorem fixedMultiplicityPalette_manuscript : FixedMultiplicityPalette := by
  classical
  intro μ hμ b hb L oddL hL
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 2 := ⟨L - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  let t := μ + 1
  obtain ⟨γ, M₁, hγ, _, sample⟩ := exists_initialFixedLayers_multigraph μ hμ b hb k hk
  obtain ⟨M₂, _, repair⟩ := exists_scheduled_palette_transfer (k + 2) t hL oddL hγ
    (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨η, M₃, hη, solve⟩ := allWidth_simplePalette_solver simplePrescribedPalette_theorem
    (γ / 2) (by positivity) (k + 2) oddL hL
  refine ⟨η, max (max M₁ M₂) M₃, hη, ?_⟩
  intro V E _ _ _ G K q P multiplicity size respect walks hP
  have size₁ : M₁ ≤ K.scale := (le_max_left ..).trans ((le_max_left ..).trans size)
  have size₂ : M₂ ≤ K.scale := (le_max_right ..).trans ((le_max_left ..).trans size)
  have size₃ : M₃ ≤ K.scale := (le_max_right ..).trans size
  rcases sample G K q P multiplicity size₁ respect walks hP.size with trivialColour | sampleD
  · exact trivialColour
  let D := Classical.choice sampleD
  let B (j : Fin t) := (univ : Finset (Fin q)).filter (fun c => D.bucket c = j)
  let initial (j : Fin t) (p : Sym2 V) : ℤ := initialSimpleCount (D.allocation p).occupied j
  let initialNat (j : Fin t) (p : Sym2 V) : ℕ := if j ∈ (D.allocation p).occupied then 1 else 0
  let wanted (j : Fin t) (v : V) : ℤ := (P v ∩ B j).card
  let deficit (j : Fin t) (v : V) := wanted j v - bundleDegree G.paletteBundleRow (initial j) v
  let ε := (K.scale : ℝ) ^ (2 / 3 : ℝ)
  let h := ⌊2 * ε⌋₊
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hpow : (h : ℝ) ≤ (2 : ℝ) * (K.scale : ℝ) ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
  have initNat (j : Fin t) (p : Sym2 V) : (initialNat j p : ℤ) = initial j p := by
    simp only [initialNat, initial, initialSimpleCount, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  have bucket_card (j : Fin t) (v : V) : (P v ∩ B j).card = bucketPaletteSize D.bucket (P v) j := by
    unfold bucketPaletteSize
    apply congrArg Finset.card
    ext c
    simp [B]
  have init_deg (j : Fin t) (v : V) :
      bundleDegree G.paletteBundleRow (initial j) v = allocationDegree D.allocation (G.paletteBundleRow v) j :=
    (allocationDegree_eq_sum_initialSimpleCount D.allocation (G.paletteBundleRow v) j).symm
  have init_sum (p : Sym2 V) :
      (∑ j, initial j p) = ((G.paletteBundleCopies p).card : ℤ) := by
    unfold initial
    rw [sum_initialSimpleCount, LayerChoice.occupied_card]
  have countsTotal (v : V) : (∑ j, wanted j v) = ∑ j, bundleDegree G.paletteBundleRow (initial j) v := by
    have hw : (∑ j, wanted j v) = (G.degree v : ℤ) := by
      simp only [wanted, bucket_card, ← Nat.cast_sum, sum_bucketPaletteSize, hP.size]
    have hi : (∑ j, bundleDegree G.paletteBundleRow (initial j) v) = (G.degree v : ℤ) := by
      unfold bundleDegree
      rw [Finset.sum_comm]
      simp only [init_sum, ← Nat.cast_sum, ← G.paletteBundle_total_degree]
    exact hw.trans hi.symm
  have balance (j : Fin t) : BalancedDeficit K (deficit j) := by
    have h := G.bundle_deficit_balanced K respect P (η * K.scale) hP.colour_limit (B j) (initialNat j)
    simpa only [initNat, layerPalette, deficit, wanted] using h
  have deficitAbs (j : Fin t) (v : V) : (deficit j v).natAbs ≤ h := by
    apply Nat.le_floor
    have heq : ((deficit j v).natAbs : ℝ) = |(deficit j v : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [heq]
    have bound := D.deficit v j
    have hd : (deficit j v : ℝ) = (bucketPaletteSize D.bucket (P v) j : ℝ) -
        (allocationDegree D.allocation (G.paletteBundleRow v) j : ℝ) := by
      simp only [deficit, wanted, init_deg, bucket_card, Int.cast_sub, Int.cast_natCast]
    rw [hd, abs_sub_comm]
    exact bound.le
  have Fitted (l : ℕ) (i : Fin μ) (s : ℤ) (hs : |s| = 1) (u v : V)
      (large : γ * (K.scale : ℝ) ^ l ≤
        ((sampledSimplePaths (n := l) G.simpleSupport.Adj u v D.allocation
          (fun p => alternatingRequirement i (decide (0 < s)) p.val)).card : ℝ)) :
      ∃ F : Finset (Fin l → V), γ * (K.scale : ℝ) ^ l ≤ F.card ∧
        ∀ f ∈ F, InternalSimple u v f ∧ IsSupportWalk G.simpleSupport.Adj u v f ∧
          ∀ p : Fin (l + 1), ∀ layer : Fin t,
          let e := pathEdge u v f p
          let value := initial layer e + transferFactor i.castSucc (Fin.last μ) layer * alternatingSign s p.val
          0 ≤ value ∧ value ≤ 1 := by
    let F := sampledSimplePaths (n := l) G.simpleSupport.Adj u v D.allocation
      (fun p => alternatingRequirement i (decide (0 < s)) p.val)
    refine ⟨F, large, fun f hf => ?_⟩
    change f ∈ sampledSimplePaths _ _ _ _ _ at hf
    simp only [sampledSimplePaths, Finset.mem_filter] at hf
    have walk := mem_simplePaths.mp hf.1
    exact ⟨walk.2, walk.1, fun p j => alternatingRequirement_legal _ i s hs p.val (hf.2 p) j⟩
  have enough (j : Fin t) (hj : j ≠ Fin.last μ) (op : Bool) (u v : V) (s : ℤ) (hs : |s| = 1)
      (elig : if op then oddPathEndpoints K u v else evenPathEndpoints K u v) :
      let l := if op then k + 2 - 1 else k + 2
      ∃ F : Finset (Fin l → V), γ * (K.scale : ℝ) ^ l ≤ F.card ∧
        ∀ f ∈ F, InternalSimple u v f ∧ IsSupportWalk G.simpleSupport.Adj u v f ∧
          ∀ p : Fin (l + 1), ∀ layer : Fin t,
          let e := pathEdge u v f p
          let value := initial layer e + transferFactor j (Fin.last μ) layer * alternatingSign s p.val
          0 ≤ value ∧ value ≤ 1 := by
    have hjlt : j.val < μ := by
      have hjle : j.val ≤ μ := by have := j.isLt; omega
      exact lt_of_le_of_ne hjle (fun he => hj (Fin.ext he))
    let i : Fin μ := ⟨j.val, hjlt⟩
    have eq : i.castSucc = j := Fin.ext rfl
    cases op
    · change evenPathEndpoints K u v at elig
      dsimp only
      rw [← eq]
      exact Fitted (k + 2) i s hs u v (D.even_repair i (decide (0 < s)) u v elig).le
    · change oddPathEndpoints K u v at elig
      dsimp only
      rw [← eq]
      exact Fitted (k + 1) i s hs u v (D.odd_repair i (decide (0 < s)) u v elig).le
  obtain ⟨final, used, bounds, conserved, degrees, unchanged, _, survive⟩ :=
    repair K (show Fintype.card (Fin t) ≤ t by simp) h size₂ hpow
      G.paletteBundleRow G.simpleSupport.Adj (fun _ h => G.simpleSupport.ne_of_adj h rfl)
      (fun u v huv w => (G.mem_paletteBundleRow_mk u v w).trans
        (and_iff_right (show 0 < G.multiplicity u v from huv)))
      (Fin.last μ) initial (fun _ _ => 0) (fun _ _ => 1) wanted
      (fun j e => initialSimpleCount_bounds (D.allocation e).occupied j) countsTotal
      (fun j _ => balance j) deficitAbs enough
  let finalNat (j : Fin t) (p : Sym2 V) := (final j p).toNat
  have castFinal (j : Fin t) (p : Sym2 V) : (finalNat j p : ℤ) = final j p :=
    Int.toNat_of_nonneg (bounds j p).1
  have hfinalTotal (p : Sym2 V) : (∑ j, finalNat j p) = (G.paletteBundleCopies p).card := by
    exact_mod_cast (show (∑ j, (finalNat j p : ℤ)) = ((G.paletteBundleCopies p).card : ℤ) by
      simp only [castFinal, conserved, init_sum])
  have hfinalCap (j : Fin t) (p : Sym2 V) : finalNat j p ≤ 1 := by
    have h := (bounds j p).2.1
    rw [← castFinal] at h
    exact_mod_cast h
  have hfinalDeg (j : Fin t) (v : V) :
      (P v ∩ B j).card = ∑ p ∈ G.paletteBundleRow v, finalNat j p := by
    exact_mod_cast (show ((P v ∩ B j).card : ℤ) = ∑ p ∈ G.paletteBundleRow v, (finalNat j p : ℤ) by
      simp only [castFinal]
      exact (degrees j v).symm)
  have cover : univ.biUnion B = (univ : Finset (Fin q)) := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨D.bucket c, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have disj (i j : Fin t) (hij : i ≠ j) : Disjoint (B i) (B j) := by
    refine disjoint_left.mpr (fun c h₁ h₂ => hij ?_)
    exact (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
  have faithful (j : Fin t) (u v : V) (uv : K.admissible u v) :
      ∃ F : Finset (Fin (k + 2 - 1) → V), γ / 2 * (K.scale : ℝ) ^ (k + 2 - 1) ≤ F.card ∧
        ∀ f ∈ F, ∀ p : Fin (k + 2 - 1 + 1), 0 < finalNat j (pathEdge u v f p) := by
    let F := sampledSimplePaths (n := k + 1) G.simpleSupport.Adj u v D.allocation
      (fun _ => .present j)
    let live := F.filter (fun f => Disjoint (pathBundles u v f) used)
    have lower := survive (k + 1) u v F (by omega) (by omega) (D.layer_paths j u v (Or.inl uv)).le
    have hs : k + 2 - 1 = k + 1 := by omega
    rw [hs]
    refine ⟨live, lower, fun f hf p => ?_⟩
    have keep : f ∈ F ∧ Disjoint (pathBundles u v f) used := by
      simpa only [live, Finset.mem_filter] using hf
    let e := pathEdge u v f p
    have own : e ∈ pathBundles u v f := by
      simp only [e, pathBundles, mem_image, mem_univ, true_and]
      exact ⟨p, rfl⟩
    have unused : e ∉ used := fun he => disjoint_left.mp keep.2 own he
    have hasColour : j ∈ (D.allocation e).occupied := by
      have h := keep.1
      simp only [F, sampledSimplePaths, Finset.mem_filter] at h
      exact h.2 p
    have finalOne : final j e = 1 := by
      rw [unchanged j e unused]
      simp [initial, initialSimpleCount, hasColour]
    have : (finalNat j e : ℤ) = 1 := (castFinal j e).trans finalOne
    exact_mod_cast (show (0 : ℤ) < (finalNat j e : ℤ) by omega)
  exact G.exactPalette_of_repaired_simple_layers K P finalNat B (by omega : 0 < k + 2)
    hfinalTotal hfinalCap cover disj size₃ respect hP.vertex_limit hP.colour_limit hfinalDeg faithful solve

#audit_mathlib_axioms fixedMultiplicityPalette_manuscript

end Stiebitz
