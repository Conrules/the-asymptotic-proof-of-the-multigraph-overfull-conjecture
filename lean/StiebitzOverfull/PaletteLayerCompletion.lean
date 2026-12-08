import StiebitzOverfull.PaletteLayers
import Mathlib.Tactic.Positivity

/-! The reduction from multiplicity-uniform leaf layers to the fixed palette lemma. -/

open Finset

namespace Stiebitz

variable {V : Type} [Fintype V] [DecidableEq V]

theorem walkCount_mono_rel {A B : V → V → Prop} [DecidableRel A] [DecidableRel B]
    (h : ∀ u v, A u v → B u v) (u : V) (n : ℕ) (v : V) :
    walkCount A u n v ≤ walkCount B u n v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
      rw [walkCount_succ, walkCount_succ]
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : A w v
      · simpa only [if_pos hw, if_pos (h w v hw)] using ih w
      · rw [if_neg hw]
        exact Nat.zero_le _

theorem PaletteGeometry.hasWalks_mono {K : PaletteGeometry V} {A B : V → V → Prop}
    [DecidableRel A] [DecidableRel B] {b : ℝ} {L : ℕ} (h : ∀ u v, A u v → B u v)
    (hwalk : K.hasWalks A b L) : K.hasWalks B b L := by
  intro u v huv
  exact (hwalk u v huv).trans (by exact_mod_cast walkCount_mono_rel h u L v)

omit [Fintype V] [DecidableEq V] in
theorem PaletteGeometry.respects_mono {K : PaletteGeometry V} {A B : V → V → Prop}
    (h : ∀ u v, A u v → B u v) (hr : K.respects B) : K.respects A := by
  cases K with
  | ordinary => trivial
  | bipartite S => exact fun u v huv => hr u v (h u v huv)

namespace Multigraph

variable {E : Type} [Fintype E] (G : Multigraph V E)

omit [Fintype V] in
theorem support_onEdges_le [DecidableEq E] (S : Finset E) (u v : V) :
    (G.onEdges S).simpleSupport.Adj u v → G.simpleSupport.Adj u v :=
  fun h => lt_of_lt_of_le h (G.onEdges_multiplicity_le S u v)

omit [Fintype V] in
theorem support_of_heavy {β : ℝ} {μ : ℕ} (hβ : 0 < β) (hμ : 0 < μ) (u v : V)
    (h : G.heavyAdj β μ u v) : G.simpleSupport.Adj u v := by
  have hpos : (0 : ℝ) < β * μ := mul_pos hβ (by exact_mod_cast hμ)
  exact_mod_cast hpos.trans_le h.2

/-- A fixed-multiplicity tolerance works in the bounded-multiplicity branch
    after dividing it by an upper bound on the multiplicity. -/
theorem exactPalette_of_bounded_heavy {q μ M : ℕ} {β b η : ℝ} {L : ℕ}
    (P : V → Finset (Fin q)) (K : PaletteGeometry V)
    (hβ : 0 < β) (hμ : 0 < μ) (μcap : ℕ) (hμcap : μ ≤ μcap)
    (hcap : G.maxMultiplicity ≤ μ) (hη : 0 ≤ η)
    (hsize : M ≤ K.scale) (hr : K.respects G.simpleSupport.Adj)
    (hwalk : K.hasWalks (G.heavyAdj β μ) b L)
    (hpal : PaletteConditions G.degree P K (η * μ * K.scale) (η * K.scale))
    (hsolve : ∀ {E' : Type} [Fintype E'] (H : Multigraph V E') (P' : V → Finset (Fin q)),
      H.maxMultiplicity ≤ μcap → M ≤ K.scale → K.respects H.simpleSupport.Adj →
      K.hasWalks H.simpleSupport.Adj b L →
      PaletteConditions H.degree P' K (η * μcap * K.scale) (η * μcap * K.scale) →
      H.ExactPaletteColourable P') :
    G.ExactPaletteColourable P := by
  have hμcap' : (μ : ℝ) ≤ μcap := by exact_mod_cast hμcap
  have hvertex : η * μ * K.scale ≤ η * μcap * K.scale :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμcap' hη) (Nat.cast_nonneg _)
  have hcolour : η * K.scale ≤ η * μcap * K.scale := by
    have hcap' : (1 : ℝ) ≤ μcap := by exact_mod_cast (Nat.succ_le_of_lt hμ).trans hμcap
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap' hη) (Nat.cast_nonneg K.scale)
  have hlimit : PaletteColourConditions P (η * μcap * K.scale) K := by
    cases K with
    | ordinary =>
      intro i
      exact ⟨(hpal.colour_limit i).1, (hpal.colour_limit i).2.trans hcolour⟩
    | bipartite S =>
      intro i
      exact ⟨(hpal.colour_limit i).1, (hpal.colour_limit i).2.1.trans hcolour,
        (hpal.colour_limit i).2.2.trans hcolour⟩
  exact hsolve G P (hcap.trans hμcap) hsize hr (K.hasWalks_mono (G.support_of_heavy hβ hμ) hwalk)
    ⟨hpal.size, fun v => (hpal.vertex_limit v).trans hvertex, hlimit⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Interpret a colouring of every copy in a layer as a partial colouring of the original graph. -/
def flattenLayer {S : Finset E} {r : ℕ} (C : (G.onEdges S).ColouringOn univ r) :
    G.ColouringOn S r where
  colour e := C.colour ⟨e, mem_univ e⟩
  proper := by
    intro e f hne hadj
    exact C.proper (fun h => hne (congrArg Subtype.val h)) hadj

omit [Fintype V] [Fintype E] in
theorem flattenLayer_coloursAt {S : Finset E} {r : ℕ} (C : (G.onEdges S).ColouringOn univ r) (v : V) :
    (G.flattenLayer C).coloursAt v = C.coloursAt v := by
  ext i
  rw [ColouringOn.mem_coloursAt, ColouringOn.mem_coloursAt]
  constructor
  · rintro ⟨e, he, hc⟩
    exact ⟨⟨e, mem_univ e⟩, he, hc⟩
  · rintro ⟨e, he, hc⟩
    exact ⟨e.val, he, hc⟩

/-- Once a split produces leaf layers with the prescribed palette sizes and
    omission bounds, the fixed-multiplicity theorem colours every leaf.
    Geometry and per-colour bounds are inherited and are not separate inputs. -/
theorem exactPalette_of_fixed_leaf_layers [DecidableEq E] {q cap M : ℕ}
    {η b : ℝ} {L : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (K : PaletteGeometry V) (P : V → Finset (Fin q))
    (parts : I → Finset E) (width : I → ℕ) (bucket : ∀ i, Fin (width i) ↪ Fin q)
    (hcover : univ.biUnion parts = (univ : Finset E))
    (hedge : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (hpcover : ∀ v a, a ∈ P v → ∃ i, a ∈ (univ : Finset (Fin (width i))).map (bucket i))
    (hpdisj : ∀ i j, i ≠ j → Disjoint ((univ : Finset (Fin (width i))).map (bucket i))
      ((univ : Finset (Fin (width j))).map (bucket j)))
    (hsize : M ≤ K.scale) (hgeom : K.respects G.simpleSupport.Adj)
    (hcolours : PaletteColourConditions P (η * K.scale) K)
    (hcap : ∀ i, (G.onEdges (parts i)).maxMultiplicity ≤ cap)
    (hwalk : ∀ i, K.hasWalks (G.onEdges (parts i)).simpleSupport.Adj b L)
    (hdegree : ∀ i v, (restrictPalette (bucket i) (P v)).card = (G.onEdges (parts i)).degree v)
    (homit : ∀ i v, ((width i - (restrictPalette (bucket i) (P v)).card : ℕ) : ℝ) ≤ η * K.scale)
    (hsolve : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F]
      (H : Multigraph W F) (J : PaletteGeometry W) (r : ℕ) (pal : W → Finset (Fin r)),
      H.maxMultiplicity ≤ cap → M ≤ J.scale → J.respects H.simpleSupport.Adj →
      J.hasWalks H.simpleSupport.Adj b L →
      PaletteConditions H.degree pal J (η * J.scale) (η * J.scale) → H.ExactPaletteColourable pal) :
    G.ExactPaletteColourable P := by
  have hleaf (i : I) : (G.onEdges (parts i)).ExactPaletteColourable
      (fun v => restrictPalette (bucket i) (P v)) :=
    hsolve _ K _ _ (hcap i) hsize (K.respects_mono (G.support_onEdges_le (parts i)) hgeom)
      (hwalk i) ⟨hdegree i, homit i, hcolours.restrict (bucket i)⟩
  choose C hC using hleaf
  exact exactPalette_of_bucketLayers P parts width bucket hcover hedge hpcover hpdisj
    (fun i => G.flattenLayer (C i)) (fun i v => (G.flattenLayer_coloursAt (C i) v).trans (hC i v))

end Multigraph

end Stiebitz
