import StiebitzOverfull.PaletteUniformBisection
import StiebitzOverfull.PaletteBisectionHelpers
import StiebitzOverfull.PaletteBundleBalance
import StiebitzOverfull.PaletteScheduledTransfer
import StiebitzOverfull.PalettePairSplitting

/-! The original Appendix A.3 bisection. Rounded children are repaired
using the original heavy support, whose bundle counts remain positive at
every level. -/

open Finset
open scoped BigOperators

namespace Stiebitz

open PaletteRepair PalettePathCounting

set_option maxHeartbeats 2300000 in
/-- A bisection at an arbitrary permitted depth has the exact palette
degrees and preserves both error recurrences. -/
theorem manuscript_uniform_bisection_step : UniformPaletteBisectionStep := by
  intro β b hβ _ hb L oddL hL
  let k := L - 2
  have hLk : k + 2 = L := by dsimp [k]; omega
  obtain ⟨γ, Mpath, hγ, _, pathFamilies⟩ := dense_support_candidate_paths b hb k
  obtain ⟨Mrep, _, repair⟩ := exists_scheduled_palette_transfer L 2 hL oddL hγ (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨max (10^12) (max Mpath Mrep), ?_⟩
  intro V E _ _ _ _ G K q μ P hM hμ _ geom walks bound cols level cutoff parent copies valid
  let m := K.scale
  let radius : ℝ := (m : ℝ) ^ (2/3 : ℝ)
  have large : 10^12 ≤ m := (le_max_left _ _).trans hM
  have largeP : Mpath ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have largeR : Mrep ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have rad : 0 ≤ radius := by positivity
  obtain ⟨B⟩ := exists_balanced_bucket_split P m large K.card_le_two_scale parent
  obtain ⟨left, right, conserved, rounded, degreeNear⟩ :=
    exists_balanced_pair_split copies G.paletteBundleRow m large K.card_le_two_scale (G.paletteBundleRow_card_le K geom)
  let child (j : Bool) := if j then left else right
  have childTotal (e) : ∑ j, child j e = copies e := by
    simpa [Fintype.sum_bool, child, add_comm] using conserved e
  have roundedChild (j : Bool) (e) : |(child j e : ℝ) - (copies e : ℝ) / 2| ≤ 1 / 2 := by
    cases j
    · exact (rounded e).2
    · exact (rounded e).1
  have rawDegree (j : Bool) (v : V) :
      |(∑ e ∈ G.paletteBundleRow v, (child j e : ℝ)) -
        (∑ e ∈ G.paletteBundleRow v, (copies e : ℝ))/2| < radius := by
    cases j
    · exact (degreeNear v).2
    · exact (degreeNear v).1
  let wanted (j : Bool) (v : V) : ℤ := (layerPalette P (B.bucket j) v).card
  let initial (j : Bool) (e : Sym2 V) : ℤ := child j e
  have whole (v : V) : (∑ j, wanted j v) = ∑ j, bundleDegree G.paletteBundleRow (initial j) v := by
    have hpalette : (∑ j : Bool, (layerPalette P (B.bucket j) v).card) = (layerPalette P parent v).card :=
      B.sum_palette_card v
    change (∑ j : Bool, ((layerPalette P (B.bucket j) v).card : ℤ)) =
      ∑ j : Bool, ∑ e ∈ G.paletteBundleRow v, (child j e : ℤ)
    rw [← Nat.cast_sum, hpalette, ← valid.degree v, sum_comm]
    simp_rw [← Nat.cast_sum, childTotal]
  let deficit (j : Bool) (v : V) := wanted j v - bundleDegree G.paletteBundleRow (initial j) v
  let h := ⌊2 * radius⌋₊
  have hcap : (h : ℝ) ≤ 2 * radius := Nat.floor_le (by positivity)
  have small (j : Bool) (v : V) : (deficit j v).natAbs ≤ h := by
    apply intDeficit_natAbs_floor
    have degreeEq : ((layerPalette P parent v).card : ℝ) =
        ∑ e ∈ G.paletteBundleRow v, (copies e : ℝ) := by exact_mod_cast (valid.degree v).symm
    have hp := abs_le.mp (B.palette_error j v)
    have hd := abs_lt.mp (rawDegree j v)
    rw [degreeEq] at hp
    simp only [deficit, wanted, bundleDegree, initial, Int.cast_sub, Int.cast_natCast, Int.cast_sum]
    rw [abs_le]
    exact ⟨by linarith only [hp.1, hd.2], by linarith only [hp.2, hd.1]⟩
  have balanced (j : Bool) : BalancedDeficit K (deficit j) :=
    G.bundle_deficit_balanced K geom P bound cols (B.bucket j) (child j)
  rcases K.oddEndpoints_or_no_edges G.simpleSupport.Adj geom with
    hasOpposite | noEdges
  · have hsymm : ∀ ⦃u v : V⦄, G.heavyAdj β μ u v → G.heavyAdj β μ v u := by
      intro u v hadj
      refine ⟨hadj.1.symm, ?_⟩
      rw [G.multiplicity_comm v u]
      exact hadj.2
    have support {u v : V} (hadj : G.heavyAdj β μ u v) : G.simpleSupport.Adj u v :=
      G.support_of_heavy hβ hμ u v hadj
    have hfitted : K.respects (G.heavyAdj β μ) := K.respects_mono (fun _ _ h => support h) geom
    have path := pathFamilies V (G.heavyAdj β μ) K hsymm (fun v hv => hv.1 rfl)
      K.card_le_two_scale hfitted hasOpposite largeP (hLk.symm ▸ walks)
    have hpath (op : Bool) (u v : V)
        (eligible : if op then oddPathEndpoints K u v else evenPathEndpoints K u v) :
        γ * (m : ℝ) ^ (if op then L - 1 else L) ≤
          ((simplePaths (G.heavyAdj β μ) u v (if op then L - 1 else L)).card : ℝ) := by
      cases op
      · have hp := path.2 u v eligible
        rw [hLk] at hp
        exact hp
      · have eq : k + 1 = L - 1 := by omega
        have hp := path.1 u v eligible
        rw [eq] at hp
        exact hp
    have hbefore (j : Bool) {u v : V} (he : G.heavyAdj β μ u v) :
        1 ≤ (initial j s(u, v) : ℤ) := by
      have hp := (abs_le.mp (valid.multiplicity_error s(u, v))).1
      have hr := (abs_le.mp (roundedChild j s(u, v))).1
      have hlarge : (4 : ℝ) ≤ ((G.paletteBundleCopies s(u, v)).card : ℝ) / 2 ^ (level + 1) := by
        apply cutoff.trans
        rw [G.paletteBundleCopies_card]
        exact div_le_div_of_nonneg_right he.2 (by positivity)
      rw [pow_succ, div_mul_eq_div_div] at hlarge
      have calc' : (1 : ℝ) ≤ child j s(u, v) := by linarith only [hp, hr, hlarge]
      dsimp only [initial]
      exact_mod_cast calc'
    have bounded (j : Bool) (e : Sym2 V) : 0 ≤ initial j e ∧ initial j e ≤ copies e := by
      have hp := childTotal e
      rw [Fintype.sum_bool] at hp
      cases j <;> dsimp only [initial] <;> omega
    obtain ⟨final, used, hf, ht, hv, _, _, _⟩ := repair K (by simp : Fintype.card Bool ≤ 2) h largeR hcap
      G.paletteBundleRow (G.heavyAdj β μ) (fun v hx => hx.1 rfl)
      (fun u v he w => by rw [G.mem_paletteBundleRow_mk]; exact and_iff_right (support he))
      false initial (fun _ _ => 0) (fun _ e => (copies e : ℤ)) wanted bounded whole
      (fun j _ => balanced j) small
      (fun i hi op u v s hs eligible => by
        let n := if op then L - 1 else L
        refine ⟨simplePaths (G.heavyAdj β μ) u v n, hpath op u v eligible, ?_⟩
        intro f hf
        have ha := mem_simplePaths.mp hf
        refine ⟨ha.2, ha.1, ?_⟩
        intro j layer
        have lower (b : Bool) : 1 ≤ initial b (pathEdge u v f j) := hbefore b (ha.1 j)
        have sum : initial false (pathEdge u v f j) + initial true (pathEdge u v f j) =
            copies (pathEdge u v f j) := by
          change ((child false (pathEdge u v f j) : ℕ) : ℤ) + ↑(child true (pathEdge u v f j)) =
            ↑(copies (pathEdge u v f j))
          have hh := childTotal (pathEdge u v f j)
          rw [Fintype.sum_bool] at hh
          exact_mod_cast (show child false (pathEdge u v f j) + child true (pathEdge u v f j) =
            copies (pathEdge u v f j) by simpa [add_comm] using hh)
        have asgn : |alternatingSign s j.val| ≤ 1 := by
          by_cases even : j.val % 2 = 0 <;> simp [alternatingSign, even, hs]
        have fac : |transferFactor i false layer| ≤ 1 := by
          unfold transferFactor
          split_ifs <;> norm_num
        have both : |transferFactor i false layer * alternatingSign s j.val| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul fac asgn (abs_nonneg _) (by decide : (0 : ℤ) ≤ 1)).trans (by decide)
        have ranges := abs_le.mp both
        have l₀ := lower false
        have l₁ := lower true
        dsimp only
        cases layer <;> omega)
    let out (j : Bool) (e : Sym2 V) := (final j e).toNat
    have cast (j e) : (out j e : ℤ) = final j e := Int.toNat_of_nonneg (hf j e).1
    refine ⟨⟨B.bucket, out, B.colors, B.subset, ?_, ?_, ?_, B.omission_le⟩⟩
    · intro e
      have eq := ht e
      simp_rw [← cast, initial, ← Nat.cast_sum, childTotal] at eq
      exact_mod_cast eq
    · intro j v
      have eq := hv j v
      simp_rw [bundleDegree, ← cast, ← Nat.cast_sum, wanted] at eq
      exact_mod_cast eq
    · intro j e
      have hd : |(out j e : ℝ) - (child j e : ℝ)| ≤ 1 := by
        have hb := (hf j e).2.2
        rw [← cast] at hb
        dsimp only [initial] at hb
        exact_mod_cast hb
      have eq : (out j e : ℝ) - (copies e : ℝ)/2 =
          ((out j e : ℝ) - (child j e : ℝ)) + ((child j e : ℝ) - (copies e : ℝ)/2) := by ring
      rw [eq]
      exact (abs_add_le _ _).trans (by linarith only [hd, roundedChild j e])
  · have rowEmpty (v : V) : G.paletteBundleRow v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p
      induction p using Sym2.inductionOn with
      | _ u w =>
        intro hp
        exact noEdges u w ((G.mem_paletteBundleRow_mk u w v).mp hp).1
    have zero (j : Bool) (v : V) : (layerPalette P (B.bucket j) v).card = 0 := by
      have root := valid.degree v
      rw [rowEmpty v, sum_empty] at root
      have sub : layerPalette P (B.bucket j) v ⊆ layerPalette P parent v :=
        fun c hc => mem_inter.mpr ⟨(mem_inter.mp hc).1, B.subset j (mem_inter.mp hc).2⟩
      exact Nat.eq_zero_of_le_zero ((card_le_card sub).trans_eq root.symm)
    refine ⟨⟨B.bucket, child, B.colors, B.subset, childTotal, ?_, ?_, B.omission_le⟩⟩
    · intro j v
      rw [rowEmpty v, sum_empty, zero]
    · intro j e
      exact (roundedChild j e).trans (by norm_num)

#audit_mathlib_axioms manuscript_uniform_bisection_step

end Stiebitz
