import StiebitzOverfull.PaletteBundleLayers
import StiebitzOverfull.PaletteLayerCompletion
import StiebitzOverfull.PalettePathFamilies

/-! Interpret repaired bundle counts as layers of the original copies and
colour the simple layers using the surviving odd walks and prescribed buckets. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E]

namespace Multigraph

omit [Fintype V] in
/-- A graph with empty palettes and the correct palette sizes has no edge
copies, so the empty colour range is allowed in a restricted bucket. -/
theorem exactPalette_empty (G : Multigraph V E) (P : V → Finset (Fin 0))
    (h : ∀ v, (P v).card = G.degree v) : G.ExactPaletteColourable P := by
  have noedge (e : E) : False := by
    have hp := card_pos.mpr ⟨e, G.mem_incidentEdges.mpr (Or.inl rfl)⟩
    change 0 < G.degree (G.tail e) at hp
    have hP : (P (G.tail e)).card = 0 := by simpa using card_le_univ (P (G.tail e))
    exact (Nat.ne_of_gt hp) (((h (G.tail e)).symm).trans hP)
  let C : G.ColouringOn univ 0 := ⟨fun e => (noedge e.val).elim, fun e => (noedge e.val).elim⟩
  refine ⟨C, ?_⟩
  intro v
  ext i
  exact Fin.elim0 i

open PalettePathCounting

variable [Fintype J] [DecidableEq J] [DecidableEq E]

/-- Colour each repaired simple layer and merge the colourings on the
original copy identifiers. The bucket palettes inherit all omissions, and
the surviving path families imply the required layer walk densities. -/
theorem exactPalette_of_repaired_simple_layers
    (G : Multigraph V E) (K : PaletteGeometry V) {q : ℕ} (P : V → Finset (Fin q))
    (counts : J → Sym2 V → ℕ) (B : J → Finset (Fin q))
    {η b : ℝ} {L M : ℕ} (hL : 0 < L)
    (total : ∀ p, (∑ j, counts j p) = (G.paletteBundleCopies p).card)
    (hcap : ∀ j p, counts j p ≤ 1)
    (hcover : univ.biUnion B = (univ : Finset (Fin q)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hsize : M ≤ K.scale) (hgeom : K.respects G.simpleSupport.Adj)
    (hvertex : ∀ v, ((q - (P v).card : ℕ) : ℝ) ≤ η * K.scale)
    (hcolours : PaletteColourConditions P (η * K.scale) K)
    (hdegree : ∀ j v, (P v ∩ B j).card = ∑ p ∈ G.paletteBundleRow v, counts j p)
    (hpaths : ∀ j u v, K.admissible u v →
      ∃ F : Finset (Fin (L-1) → V),
        b * (K.scale : ℝ) ^ (L-1) ≤ F.card ∧
        ∀ f ∈ F, ∀ k : Fin (L-1+1), 0 < counts j (pathEdge u v f k))
    (hsolve : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F]
      (H : Multigraph W F) (geom : PaletteGeometry W) (r : ℕ) (Q : W → Finset (Fin r)),
      H.maxMultiplicity ≤ 1 → M ≤ geom.scale → geom.respects H.simpleSupport.Adj →
      geom.hasWalks H.simpleSupport.Adj b L →
      PaletteConditions H.degree Q geom (η * geom.scale) (η * geom.scale) → H.ExactPaletteColourable Q) :
    G.ExactPaletteColourable P := by
  obtain ⟨layer, edges_cover, edges_disj, _, degree, mult⟩ := G.exists_paletteBundle_layers counts total
  let parts (j : J) := univ.filter (fun e => layer e = j)
  let width (j : J) := (B j).card
  let chart (j : J) : Fin (width j) ≃ ↥(B j) :=
    Fintype.equivOfCardEq (by simp [width])
  let bucket (j : J) : Fin (width j) ↪ Fin q :=
    (chart j).toEmbedding.trans (Function.Embedding.subtype (· ∈ B j))
  have hbucket (j : J) : univ.map (bucket j) = B j := by
    ext c
    rw [mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact (chart j a).property
    · intro h
      exact ⟨(chart j).symm ⟨c,h⟩, mem_univ _, by simp [bucket]⟩
  apply G.exactPalette_of_fixed_leaf_layers K P parts width bucket edges_cover edges_disj
    (fun v a ha => ?_) (fun i j hij => ?_) hsize hgeom hcolours
    (fun j => ?_) (fun j => ?_) (fun j v => ?_) (fun j v => ?_) hsolve
  · have hm : a ∈ univ.biUnion B := by rw [hcover]; exact mem_univ _
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm
    exact ⟨j, hbucket j ▸ hj⟩
  · rw [hbucket i, hbucket j]
    exact hdisj i j hij
  · apply ((G.onEdges (parts j)).maxMultiplicity_le_iff 1).mpr
    intro a c
    rw [mult]
    exact hcap j s(a,c)
  · intro a c hac
    obtain ⟨F,hF,ha⟩ := hpaths j a c hac
    let G' := G.onEdges (parts j)
    have hsubset : F ⊆ walkSequences G'.simpleSupport.Adj a c (L-1) := by
      intro f hf
      apply mem_walkSequences.mpr
      intro k
      change 0 < G'.multiplicity (pathVertex a c f k.castSucc) (pathVertex a c f k.succ)
      rw [mult]
      exact ha f hf k
    have hc := card_le_card hsubset
    rw [card_walkSequences, Nat.sub_add_cancel (by omega)] at hc
    exact hF.trans (by exact_mod_cast hc)
  · have hpal := congrArg Finset.card (map_restrictPalette (bucket j) (P v))
    rw [hbucket j, card_map] at hpal
    exact hpal.trans ((hdegree j v).trans (degree j v).symm)
  · have hle := card_missing_restrict_le (bucket j) (P v)
    rw [card_compl, card_compl] at hle
    simp only [Fintype.card_fin] at hle
    exact (by exact_mod_cast hle : ((width j - (restrictPalette (bucket j) (P v)).card : ℕ) : ℝ) ≤
      ((q - (P v).card : ℕ) : ℝ)).trans (hvertex v)

#audit_mathlib_axioms exactPalette_empty
#audit_mathlib_axioms exactPalette_of_repaired_simple_layers

end Multigraph

/-- The cited simple-graph theorem, with the degenerate zero-width buckets
handled directly. This is the solver interface for repaired simple layers. -/
theorem allWidth_simplePalette_solver (simple : SimplePrescribedPalette)
    (b : ℝ) (hb : 0 < b) (L : ℕ) (hodd : Odd L) (hL : 3 ≤ L) :
    ∃ (η : ℝ) (M : ℕ), 0 < η ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      (H : Multigraph V E) (K : PaletteGeometry V) (q : ℕ) (P : V → Finset (Fin q)),
      H.maxMultiplicity ≤ 1 → M ≤ K.scale → K.respects H.simpleSupport.Adj →
      K.hasWalks H.simpleSupport.Adj b L →
      PaletteConditions H.degree P K (η * K.scale) (η * K.scale) → H.ExactPaletteColourable P := by
  obtain ⟨η,M,hη,run⟩ := fixedPalette_one_of_simple simple b hb L hodd hL
  refine ⟨η,M,hη,?_⟩
  intro V E _ _ _ H K q P hcap hsize hgeom hwalk hpal
  cases q with
  | zero => exact H.exactPalette_empty P hpal.size
  | succ q => exact run H K (q+1) P (Nat.zero_lt_succ _) hcap hsize hgeom hwalk hpal

#audit_mathlib_axioms allWidth_simplePalette_solver

end Stiebitz
