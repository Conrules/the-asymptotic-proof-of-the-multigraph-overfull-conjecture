import Upstream.PaletteLayerSelection
import StiebitzOverfull.PalettePathLowerBounds
import StiebitzOverfull.PaletteInfluenceBridge

/-! Concrete path tests for the manuscript's initial simple-layer experiment.
Odd single-layer paths will survive the repair. The alternating odd and even
paths supply either sign of the initial deficit transfer into a nonbuffer layer. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.PalettePathConcentration

open PalettePathCounting PalettePathSampling PaletteLayerSample

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A signed alternating requirement, with `grow` true when the first
nonbuffer endpoint needs an additional incident edge. -/
def alternatingRequirement {μ : ℕ} (i : Fin μ) (grow : Bool) (j : ℕ) : Requirement (μ + 1) :=
  if grow = decide (j % 2 = 0) then .exclusive (Fin.last μ) i.castSucc
  else .exclusive i.castSucc (Fin.last μ)

theorem alternatingRequirement_valid {μ a : ℕ} (i : Fin μ) (grow : Bool) (j : ℕ)
    (apos : 0 < a) (amax : a ≤ μ) : (alternatingRequirement i grow j).valid a := by
  unfold alternatingRequirement
  have hi : i.castSucc ≠ Fin.last μ := fun eq => by
    have := congrArg Fin.val eq
    simp at this
    omega
  split_ifs
  · exact ⟨apos, Nat.lt_succ_of_le amax, Ne.symm hi⟩
  · exact ⟨apos, Nat.lt_succ_of_le amax, hi⟩

/-- Count the paths that realize the specified condition at each edge position. -/
noncomputable def sampledSimplePaths {t n : ℕ} {a : Sym2 V → ℕ}
    (Adj : V → V → Prop) (x y : V) (allocation : ∀ p, LayerChoice t (a p))
    (condition : Fin (n + 1) → Requirement t) : Finset (Fin n → V) :=
  (simplePaths Adj x y n).filter fun f =>
    ∀ j, (condition j).satisfied (allocation (pathEdge x y f j)).occupied

private noncomputable def requirementAtBundle {t n : ℕ} (x y : V) (f : Fin n → V)
    (condition : Fin (n + 1) → Requirement t) (p : Sym2 V) : Requirement t :=
  if h : ∃ j, pathEdge x y f j = p then condition h.choose else condition 0

omit [Fintype V] in
private theorem requirementAtBundle_pathEdge {t n : ℕ} {x y : V} {f : Fin n → V}
    (hn : 2 ≤ n) (h : InternalSimple x y f) (condition : Fin (n + 1) → Requirement t)
    (k : Fin (n + 1)) :
    requirementAtBundle x y f condition (pathEdge x y f k) = condition k := by
  let hex : ∃ j, pathEdge x y f j = pathEdge x y f k := ⟨k, rfl⟩
  rw [requirementAtBundle, dif_pos hex, pathEdge_injective hn h hex.choose_spec]

private theorem sampledSimplePaths_eq_patternCount {t n : ℕ} {a : Sym2 V → ℕ}
    (hn : 2 ≤ n) (Adj : V → V → Prop) (x y : V) (allocation : ∀ p, LayerChoice t (a p))
    (condition : Fin (n + 1) → Requirement t) :
    (sampledSimplePaths Adj x y allocation condition).card =
      patternCount (simplePaths Adj x y n) (pathBundles x y)
        (fun f p => (requirementAtBundle x y f condition p).event) allocation := by
  unfold sampledSimplePaths patternCount
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter]
  apply and_congr_right_iff.mpr
  intro hf
  have simple := (mem_simplePaths.mp hf).2
  constructor
  · intro h p hp
    have hp' : ∃ k, pathEdge x y f k = p := by
      simpa only [pathBundles, mem_image, mem_univ, true_and] using hp
    obtain ⟨k, rfl⟩ := hp'
    change (requirementAtBundle x y f condition (pathEdge x y f k)).satisfied _
    rw [requirementAtBundle_pathEdge hn simple]
    exact h k
  · intro h k
    have hmem : pathEdge x y f k ∈ pathBundles x y f := by
      simp only [pathBundles, mem_image, mem_univ, true_and]
      exact ⟨k, rfl⟩
    have hk := h _ hmem
    change (requirementAtBundle x y f condition (pathEdge x y f k)).satisfied _ at hk
    rwa [requirementAtBundle_pathEdge hn simple] at hk

private abbrev OddPair (K : PaletteGeometry V) := {p : V × V // oddPathEndpoints K p.1 p.2}
private abbrev EvenPair (K : PaletteGeometry V) := {p : V × V // evenPathEndpoints K p.1 p.2}
private abbrev FixedPathTest (μ : ℕ) (K : PaletteGeometry V) :=
  (Fin (μ + 1) × OddPair K) ⊕ ((Fin μ × Bool) × (OddPair K ⊕ EvenPair K))

omit [Fintype V] [DecidableEq V] in
private def testEndpoints {μ : ℕ} {K : PaletteGeometry V} : FixedPathTest μ K → V × V
  | .inl p => p.2.val
  | .inr (_, .inl p) => p.val
  | .inr (_, .inr p) => p.val

omit [Fintype V] [DecidableEq V] in
private def testInternal {μ : ℕ} {K : PaletteGeometry V} (k : ℕ) : FixedPathTest μ K → ℕ
  | .inr (_, .inr _) => k + 2
  | _ => k + 1

omit [Fintype V] [DecidableEq V] in
private def testCondition {μ : ℕ} {K : PaletteGeometry V} (k : ℕ) (j : FixedPathTest μ K)
    (i : Fin (testInternal k j + 1)) : Requirement (μ + 1) :=
  match j with
  | .inl a => .present a.1
  | .inr a => alternatingRequirement a.1.1 a.1.2 i.val

omit [DecidableEq V] in
private theorem card_fixedPathTest_le (μ : ℕ) (K : PaletteGeometry V)
    {m : ℕ} (hV : Fintype.card V ≤ 2 * m) :
    Fintype.card (FixedPathTest μ K) ≤ (4 * ((μ + 1) + 4 * μ)) * m ^ 2 := by
  classical
  have ho : Fintype.card (OddPair K) ≤ Fintype.card V * Fintype.card V := by
    rw [← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  have he : Fintype.card (EvenPair K) ≤ Fintype.card V * Fintype.card V := by
    rw [← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  have hSquare : Fintype.card V * Fintype.card V ≤ (2 * m) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hV hV
  have ho' := ho.trans hSquare
  have he' := he.trans hSquare
  simp only [FixedPathTest, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    _ ≤ (μ + 1) * (2 * m)^2 + μ * 2 * ((2 * m)^2 + (2 * m)^2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ho') (Nat.mul_le_mul_left _ (Nat.add_le_add ho' he'))
    _ = _ := by ring

/-- Data produced by the exact initial experiment in Appendix A.2. -/
structure InitialFixedLayers {C : Type} {μ k : ℕ}
    (Adj : V → V → Prop) (K : PaletteGeometry V) (a : Sym2 V → ℕ)
    (row : V → Finset (Sym2 V)) (palettes : V → Finset C) (γ : ℝ) where
  allocation : ∀ p, LayerChoice (μ + 1) (a p)
  bucket : C → Fin (μ + 1)
  layer_paths : ∀ (j : Fin (μ + 1)) x y, oddPathEndpoints K x y →
    γ * (K.scale : ℝ) ^ (k + 1) <
      ((sampledSimplePaths (n := k + 1) Adj x y allocation (fun _ => .present j)).card : ℝ)
  odd_repair : ∀ (j : Fin μ) (grow : Bool) x y, oddPathEndpoints K x y →
    γ * (K.scale : ℝ) ^ (k + 1) <
      ((sampledSimplePaths (n := k + 1) Adj x y allocation
        (fun i => alternatingRequirement j grow i.val)).card : ℝ)
  even_repair : ∀ (j : Fin μ) (grow : Bool) x y, evenPathEndpoints K x y →
    γ * (K.scale : ℝ) ^ (k + 2) <
      ((sampledSimplePaths (n := k + 2) Adj x y allocation
        (fun i => alternatingRequirement j grow i.val)).card : ℝ)
  deficit : ∀ v j, |(allocationDegree allocation (row v) j : ℝ) -
    (bucketPaletteSize bucket (palettes v) j : ℝ)| < 2 * (K.scale : ℝ) ^ (2 / 3 : ℝ)

set_option maxHeartbeats 1800000 in
/-- A single sampled allocation and palette split attain all the path and
initial deficit bounds in the fixed-multiplicity argument. -/
theorem exists_initialFixedLayers (μ : ℕ) (hμ : 0 < μ) (b : ℝ) (hb : 0 < b) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (γ : ℝ) (M : ℕ), 0 < γ ∧ 1 ≤ M ∧
      ∀ {U C : Type} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
        (Adj : U → U → Prop) [DecidableRel Adj] (K : PaletteGeometry U)
        (a : Sym2 U → ℕ) (row : U → Finset (Sym2 U)) (palettes : U → Finset C),
        (∀ ⦃u v⦄, Adj u v → Adj v u) → (∀ x, ¬ Adj x x) →
        (∀ u v, Adj u v → 0 < a s(u,v)) → (∀ p, a p ≤ μ) →
        Fintype.card U ≤ 2 * K.scale → K.respects Adj →
        (∀ x, ∃ y, oddPathEndpoints K x y) → M ≤ K.scale → K.hasWalks Adj b (k + 2) →
        (∀ v, (row v).card ≤ 2 * K.scale) →
        (∀ v, (palettes v).card ≤ μ * K.scale) →
        (∀ v, ∑ i ∈ row v, a i = (palettes v).card) →
        Nonempty (InitialFixedLayers (μ := μ) (k := k) Adj K a row palettes γ) := by
  classical
  obtain ⟨η, M₁, hη, _, candidates⟩ := dense_support_candidate_paths b hb k
  let t := μ + 1
  let γ := η * ((1 : ℝ) / t) ^ (k + 3) / 2
  let A : ℕ := 4 * ((μ + 1) + 4 * μ)
  let B : ℕ := (k + 2) * (k + 3) * 2 ^ (2 * (k + 2) - 1)
  have ht : 0 < t := by dsimp only [t]; omega
  have hμR : (0 : ℝ) < μ := by exact_mod_cast hμ
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨M₂, M₂pos, sample⟩ := exists_initial_layers_for_large_m t ht γ A B μ hγ
    (Nat.cast_nonneg _) (by exact_mod_cast hB) hμR
  refine ⟨γ, max M₁ M₂, hγ, M₂pos.trans (le_max_right ..), ?_⟩
  intro U C _ _ _ _ Adj _ K a row palettes symm noLoop on adjBound cardV fit endpoint size walks
    rowCap paletteCap total
  let : DecidableEq (Sym2 U) := @Sym2.instDecidableEq U (fun u v => Classical.propDecidable (u = v))
  obtain ⟨odd, even⟩ := candidates U Adj K symm noLoop cardV fit endpoint ((le_max_left ..).trans size) walks
  let J := FixedPathTest μ K
  let n : J → ℕ := testInternal k
  let F (j : J) := Fin (n j) → U
  let paths (j : J) : Finset (F j) := simplePaths Adj (testEndpoints j).1 (testEndpoints j).2 (n j)
  let support (j : J) (f : F j) := pathBundles (testEndpoints j).1 (testEndpoints j).2 f
  let condition (j : J) := testCondition k j
  let needs (j : J) (f : F j) := requirementAtBundle (testEndpoints j).1 (testEndpoints j).2 f (condition j)
  have hn (j : J) : 2 ≤ n j := by
    rcases j with a | ⟨a, p | p⟩ <;> change 2 ≤ k + _ <;> omega
  have hs (j : J) (f : F j) (hf : f ∈ paths j) : InternalSimple (testEndpoints j).1 (testEndpoints j).2 f :=
    (mem_simplePaths.mp hf).2
  have hsize (j : J) (f : F j) (hf : f ∈ paths j) : (support j f).card = n j + 1 :=
    card_pathBundles (hn j) (hs j f hf)
  have valid (j : J) (f : F j) (hf : f ∈ paths j) (p : Sym2 U) (hp : p ∈ support j f) :
      (needs j f p).valid (a p) := by
    have hp' : ∃ i, pathEdge (testEndpoints j).1 (testEndpoints j).2 f i = p := by
      simpa only [support, pathBundles, mem_image, mem_univ, true_and] using hp
    obtain ⟨i, rfl⟩ := hp'
    have positive : 0 < a (pathEdge (testEndpoints j).1 (testEndpoints j).2 f i) :=
      on _ _ ((mem_simplePaths.mp hf).1 i)
    have allowed := adjBound (pathEdge (testEndpoints j).1 (testEndpoints j).2 f i)
    change (requirementAtBundle _ _ f (condition j) _).valid _
    rw [requirementAtBundle_pathEdge (hn j) (hs j f hf)]
    rcases j with z | z
    · exact ⟨positive, allowed.trans (Nat.le_succ _)⟩
    · exact alternatingRequirement_valid z.1.1 z.1.2 i.val positive allowed
  have rawLower (j : J) : η * (K.scale : ℝ) ^ n j ≤ (paths j).card := by
    rcases j with ⟨_, p⟩ | ⟨_, p | p⟩
    · exact odd p.val.1 p.val.2 p.property
    · exact odd p.val.1 p.val.2 p.property
    · exact even p.val.1 p.val.2 p.property
  have lengthUpper (j : J) : n j + 1 ≤ k + 3 := by
    rcases j with z | ⟨z, p | p⟩ <;> change k + _ + 1 ≤ k + 3 <;> omega
  have hθ : 0 < (1 : ℝ) / t := by positivity
  have hθ' : (1 : ℝ) / t ≤ 1 := by
    apply (div_le_iff₀ htR).mpr
    simpa only [one_mul] using (show (1 : ℝ) ≤ t by exact_mod_cast ht)
  have lower (j : J) : 2 * (γ * (K.scale : ℝ) ^ n j) ≤
      (paths j).card * ((1 : ℝ) / t) ^ (n j + 1) := by
    have h := pow_le_pow_of_le_one hθ.le hθ' (lengthUpper j)
    calc
      _ = (η * (K.scale : ℝ) ^ n j) * ((1 : ℝ) / t) ^ (k + 3) := by dsimp [γ]; ring
      _ ≤ (paths j).card * ((1 : ℝ) / t) ^ (n j + 1) :=
        mul_le_mul (rawLower j) h (pow_nonneg hθ.le _) (Nat.cast_nonneg _)
  have influence (j : J) :
      (∑ p : Sym2 U, (patternInfluence (paths j) (support j) p)^2) ≤
        (B : ℝ) * (K.scale : ℝ) ^ (2 * n j - 1) := by
    have calcBound (l : ℕ) (u v : U) (len : l + 2 ≤ (k + 2) + 1) :
        (∑ p : Sym2 U, (patternInfluence (simplePaths Adj u v (l + 1)) (pathBundles u v) p)^2) ≤
          (B : ℝ) * (K.scale : ℝ) ^ (2 * (l + 1) - 1) := by
      have h := sum_sq_patternInfluence_scale u v l (k + 2) K.scale len cardV
        (simplePaths Adj u v (l + 1)) (fun f hf => (mem_simplePaths.mp hf).2)
      rw [show 2 * (l + 1) - 1 = 2 * l + 1 by omega]
      rw [show k + 2 + 1 = k + 3 by omega] at h
      rw [← Nat.cast_pow, ← Nat.cast_mul]
      exact h
    rcases j with z | ⟨z, p | p⟩
    · exact calcBound k _ _ (by omega)
    · exact calcBound k _ _ (by omega)
    · exact calcBound (k + 1) _ _ (by omega)
  have countTests : (Fintype.card J : ℝ) ≤ (A : ℝ) * (K.scale : ℝ)^2 := by
    dsimp only [A, J]
    exact_mod_cast card_fixedPathTest_le μ K cardV
  obtain ⟨allocation, bucket, hpaths, hdeficit⟩ := sample K.scale ((le_max_right ..).trans size)
    a (fun p => (adjBound p).trans (Nat.le_succ _)) paths support needs n
    (fun j => by have := hn j; omega) hsize valid lower influence countTests cardV
    row palettes rowCap (fun v => by exact_mod_cast paletteCap v) total
  have hsample (j : J) : γ * (K.scale : ℝ) ^ n j <
      ((sampledSimplePaths Adj (testEndpoints j).1 (testEndpoints j).2 allocation (condition j)).card : ℝ) := by
    rw [sampledSimplePaths_eq_patternCount (hn j)]
    exact hpaths j
  refine ⟨⟨allocation, bucket, ?_, ?_, ?_, hdeficit⟩⟩
  · intro i x y xy
    exact hsample (.inl (i, ⟨(x, y), xy⟩))
  · intro i grow x y xy
    exact hsample (.inr ((i, grow), .inl ⟨(x, y), xy⟩))
  · intro i grow x y xy
    exact hsample (.inr ((i, grow), .inr ⟨(x, y), xy⟩))

#audit_mathlib_axioms exists_initialFixedLayers

end Stiebitz.PalettePathConcentration
