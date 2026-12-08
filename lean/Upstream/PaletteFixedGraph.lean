import Upstream.PaletteFixedRandom
import StiebitzOverfull.PaletteBundleLayers
import StiebitzOverfull.PaletteRepairReplay
import StiebitzOverfull.PaletteRepairGeometry

/-! Interpret the finite sample on the original multigraph bundle rows and
show that exclusive requests are legal simple-layer transfers. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.PalettePathConcentration

open PalettePathCounting PaletteLayerSample PaletteRepair

/-- The initial integer number of copies of one pair in one simple layer. -/
noncomputable def initialSimpleCount {t : ℕ} (S : Finset (Fin t)) (layer : Fin t) : ℤ :=
  if layer ∈ S then 1 else 0

theorem initialSimpleCount_bounds {t : ℕ} (S : Finset (Fin t)) (layer : Fin t) :
    0 ≤ initialSimpleCount S layer ∧ initialSimpleCount S layer ≤ 1 := by
  unfold initialSimpleCount
  split_ifs <;> norm_num

/-- The alternating input specification supplies a donor and an empty
recipient on each step, for both signs of the first endpoint. -/
theorem alternatingRequirement_legal {μ : ℕ} (S : Finset (Fin (μ + 1)))
    (active : Fin μ) (s : ℤ) (unit : |s| = 1) (j : ℕ)
    (good : (alternatingRequirement active (decide (0 < s)) j).satisfied S) (layer : Fin (μ + 1)) :
    let value := initialSimpleCount S layer +
      transferFactor active.castSucc (Fin.last μ) layer * alternatingSign s j
    0 ≤ value ∧ value ≤ 1 := by
  have hactive : active.castSucc ≠ Fin.last μ := fun eq => by
    have := congrArg Fin.val eq
    simp at this
    omega
  have hs : s = 1 ∨ s = -1 := by
    by_cases hn : 0 ≤ s
    · exact Or.inl ((abs_of_nonneg hn).symm.trans unit)
    · rw [abs_of_nonpos (le_of_not_ge hn)] at unit
      exact Or.inr (by omega)
  have condition :
      (alternatingRequirement active (decide (0 < s)) j).satisfied S ↔
        if alternatingSign s j = 1 then Fin.last μ ∈ S ∧ active.castSucc ∉ S
        else active.castSucc ∈ S ∧ Fin.last μ ∉ S := by
    rcases hs with rfl | rfl <;> by_cases hj : j % 2 = 0 <;>
      simp [alternatingRequirement, alternatingSign, Requirement.satisfied, hj]
  have hd : alternatingSign s j = 1 ∨ alternatingSign s j = -1 := by
    rcases hs with rfl | rfl <;> by_cases hj : j % 2 = 0 <;> simp [alternatingSign, hj]
  have h := condition.mp good
  rcases hd with hsign | hsign
  · rw [if_pos hsign] at h
    rcases eq_or_ne layer active.castSucc with rfl | h₁
    · norm_num [initialSimpleCount, transferFactor, h.2, hsign]
    rcases eq_or_ne layer (Fin.last μ) with rfl | h₂
    · norm_num [initialSimpleCount, transferFactor, h.1, hsign, hactive.symm]
    · simpa [transferFactor, h₁, h₂] using initialSimpleCount_bounds S layer
  · rw [if_neg (show alternatingSign s j ≠ 1 by rw [hsign]; decide)] at h
    rcases eq_or_ne layer active.castSucc with rfl | h₁
    · norm_num [initialSimpleCount, transferFactor, h.1, hsign]
    rcases eq_or_ne layer (Fin.last μ) with rfl | h₂
    · norm_num [initialSimpleCount, transferFactor, h.2, hsign, hactive.symm]
    · simpa [transferFactor, h₁, h₂] using initialSimpleCount_bounds S layer

variable {I C : Type}

theorem sum_initialSimpleCount {t : ℕ} (S : Finset (Fin t)) :
    (∑ j, initialSimpleCount S j) = S.card := by
  classical
  unfold initialSimpleCount
  rw [← Finset.sum_filter]
  simp

theorem allocationDegree_eq_sum_initialSimpleCount {t : ℕ} {a : I → ℕ}
    (allocation : ∀ p, LayerChoice t (a p)) (row : Finset I) (j : Fin t) :
    (allocationDegree allocation row j : ℤ) =
      ∑ p ∈ row, initialSimpleCount (allocation p).occupied j := by
  classical
  simp only [allocationDegree, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    Nat.cast_one, initialSimpleCount]

theorem sum_bucketPaletteSize {t : ℕ} (bucket : C → Fin t) (palette : Finset C) :
    (∑ j, bucketPaletteSize bucket palette j) = palette.card := by
  classical
  exact (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

#audit_mathlib_axioms alternatingRequirement_legal
#audit_mathlib_axioms allocationDegree_eq_sum_initialSimpleCount
#audit_mathlib_axioms sum_bucketPaletteSize

open Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
private theorem single_side_empty (G : Multigraph V E) (K : PaletteGeometry V)
    (fit : K.respects G.simpleSupport.Adj) (missing : ¬ ∀ x, ∃ y, oddPathEndpoints K x y) :
    IsEmpty E := by
  classical
  push Not at missing
  obtain ⟨x, hx⟩ := missing
  refine ⟨fun e => ?_⟩
  have hadj : G.simpleSupport.Adj (G.tail e) (G.head e) :=
    Finset.card_pos.mpr ⟨e, G.mem_edgesBetween.mpr (Or.inl ⟨rfl, rfl⟩)⟩
  cases K with
  | ordinary => exact hx x (Or.inl trivial)
  | bipartite A =>
    have hcross := fit (G.tail e) (G.head e) hadj
    by_cases h : x ∈ A
    · by_cases hn : G.head e ∈ A
      · exact hx (G.tail e) (Or.inl ⟨h, fun ht => hcross.mp ht hn⟩)
      · exact hx (G.head e) (Or.inl ⟨h, hn⟩)
    · by_cases ht : G.tail e ∈ A
      · exact hx (G.tail e) (Or.inr ⟨ht, h⟩)
      · exact hx (G.head e) (Or.inr ⟨by by_contra! hn; exact ht (hcross.mpr hn), h⟩)

omit [Fintype V] [DecidableEq E] in
private theorem palette_of_empty_edges (G : Multigraph V E) (empty : IsEmpty E)
    {q : ℕ} (P : V → Finset (Fin q)) (hsize : ∀ v, (P v).card = G.degree v) :
    G.ExactPaletteColourable P := by
  classical
  let C : G.ColouringOn univ q :=
    ⟨fun e => (empty.false e.val).elim, fun {e} => (empty.false e.val).elim⟩
  refine ⟨C, fun v => ?_⟩
  have hP : P v = ∅ := by
    apply card_eq_zero.mp
    rw [hsize, Multigraph.degree]
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e _ => empty.false e)
  ext j
  rw [hP, C.mem_coloursAt]
  simp only [Finset.notMem_empty, iff_false]
  exact fun ⟨e, _, _⟩ => empty.false e.val

/-- The exact initial random-layer theorem on the original unordered pairs
of a multigraph. A degenerate bipartition is coloured directly. -/
theorem exists_initialFixedLayers_multigraph (μ : ℕ) (hμ : 0 < μ)
    (b : ℝ) (hb : 0 < b) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (γ : ℝ) (M : ℕ), 0 < γ ∧ 1 ≤ M ∧
      ∀ {U E : Type} [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
        (G : Multigraph U E) (K : PaletteGeometry U) (q : ℕ) (P : U → Finset (Fin q)),
      G.maxMultiplicity ≤ μ → M ≤ K.scale → K.respects G.simpleSupport.Adj →
      K.hasWalks G.simpleSupport.Adj b (k + 2) → (∀ v, (P v).card = G.degree v) →
      G.ExactPaletteColourable P ∨
        Nonempty (InitialFixedLayers (μ := μ) (k := k) G.simpleSupport.Adj K
          (fun p => (G.paletteBundleCopies p).card) G.paletteBundleRow P γ) := by
  classical
  obtain ⟨γ, M, hγ, hM, basic⟩ := exists_initialFixedLayers μ hμ b hb k hk
  refine ⟨γ, M, hγ, hM, ?_⟩
  intro U E _ _ _ _ G K q P cap big respect walks degree
  by_cases endpoints : ∀ x, ∃ y, oddPathEndpoints K x y
  · right
    have amax (p : Sym2 U) : (G.paletteBundleCopies p).card ≤ μ := by
      induction p using Sym2.ind with
      | h a b => rw [G.paletteBundleCopies_card]; exact (G.multiplicity_le_maxMultiplicity a b).trans cap
    have hrow (v : U) : (G.paletteBundleRow v).card ≤ K.scale := G.paletteBundleRow_card_le K respect v
    have hp (v : U) : (P v).card ≤ μ * K.scale := by
      rw [degree v, G.paletteBundle_total_degree]
      calc
        _ ≤ ∑ _p ∈ G.paletteBundleRow v, μ := sum_le_sum (fun p _ => amax p)
        _ = μ * (G.paletteBundleRow v).card := by simp [mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (hrow v)
    exact basic G.simpleSupport.Adj K (fun p => (G.paletteBundleCopies p).card) G.paletteBundleRow P
      (fun _ _ h => G.simpleSupport.adj_symm h) (fun _ h => G.simpleSupport.ne_of_adj h rfl)
      (fun u v huv => (G.paletteBundleCopies_card u v).symm ▸ huv) amax K.card_le_two_scale
      respect endpoints big walks (fun v => (hrow v).trans (by omega)) hp
      (fun v => (G.paletteBundle_total_degree v).symm.trans (degree v).symm)
  · exact Or.inl (palette_of_empty_edges G (single_side_empty G K respect endpoints) P degree)

#audit_mathlib_axioms exists_initialFixedLayers_multigraph

end Stiebitz.PalettePathConcentration
