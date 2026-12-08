import Upstream.CFSPaletteProof
import StiebitzOverfull.PaletteSimpleLayerAssembly
import Overfull.PaletteTheorem

/-! The simple-graph palette result cited by Appendix A.2. Only the
verified simple-graph theorem is used, with vertices relabelled by Fin. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz

open private card_sub_filter from Upstream.CFSPaletteProof

section Transfer

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private theorem walkCount_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (iso : G ≃g H) (u v : V) (n : ℕ) :
    walkCount H.Adj (iso u) n (iso v) = walkCount G.Adj u n v := by
  induction n generalizing v with
  | zero =>
    simp only [walkCount_zero, iso.injective.eq_iff]
  | succ n ih =>
    rw [walkCount_succ, walkCount_succ]
    rw [← iso.toEquiv.sum_comp (fun w => if H.Adj w (iso v) then walkCount H.Adj (iso u) n w else 0)]
    apply Finset.sum_congr rfl
    intro w hw
    change (if H.Adj (iso w) (iso v) then walkCount H.Adj (iso u) n (iso w) else 0) = _
    by_cases ha : G.Adj w v
    · rw [if_pos (iso.map_adj_iff.mpr ha), if_pos ha, ih]
    · rw [if_neg (fun hz => ha (iso.map_adj_iff.mp hz)), if_neg ha]

private def relabelGeometry (e : V ≃ W) : PaletteGeometry V → PaletteGeometry W
  | .ordinary => .ordinary
  | .bipartite A => .bipartite (A.map e.toEmbedding)

private theorem relabelGeometry_scale (e : V ≃ W) (K : PaletteGeometry V) :
    (relabelGeometry e K).scale = K.scale := by
  have he := Fintype.card_congr e
  cases K <;> simp [relabelGeometry, PaletteGeometry.scale, card_compl, ← he]

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
private theorem mem_relabel (e : V ≃ W) (A : Finset V) (v : V) :
    e v ∈ A.map e.toEmbedding ↔ v ∈ A := by
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, e.injective.eq_iff, exists_eq_right]

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
private theorem relabelGeometry_admissible (e : V ≃ W) (K : PaletteGeometry V) (u v : V) :
    (relabelGeometry e K).admissible (e u) (e v) ↔ K.admissible u v := by
  cases K <;> simp [relabelGeometry, PaletteGeometry.admissible]

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
private theorem relabelGeometry_respects {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (K : PaletteGeometry V) (hr : K.respects G.Adj) :
    (relabelGeometry iso.toEquiv K).respects H.Adj := by
  cases K with
  | ordinary => trivial
  | bipartite A =>
    intro u v huv
    obtain ⟨u,rfl⟩ := iso.surjective u
    obtain ⟨v,rfl⟩ := iso.surjective v
    change iso.toEquiv u ∈ A.map iso.toEquiv.toEmbedding ↔ iso.toEquiv v ∉ A.map iso.toEquiv.toEmbedding
    rw [mem_relabel, mem_relabel]
    exact hr u v (iso.map_adj_iff.mp huv)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
private theorem relabel_filter_card (e : V ≃ W) (A : Finset V) (p : V → Prop)
    [DecidablePred p] [DecidablePred (fun w => p (e.symm w))] :
    ((A.map e.toEmbedding).filter (fun w => p (e.symm w))).card = (A.filter p).card := by
  have heq : (A.map e.toEmbedding).filter (fun w => p (e.symm w)) = (A.filter p).map e.toEmbedding := by
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    simp only [Finset.mem_filter, mem_relabel, e.symm_apply_apply]
  rw [heq, card_map]

private theorem relabel_complement (e : V ≃ W) (A : Finset V) :
    (A.map e.toEmbedding)ᶜ = Aᶜ.map e.toEmbedding := by
  ext w
  obtain ⟨v,rfl⟩ := e.surjective w
  simp only [mem_compl, mem_relabel]

omit [DecidableEq V] [DecidableEq W] in
private theorem relabel_univ (e : V ≃ W) :
    (univ : Finset V).map e.toEmbedding = (univ : Finset W) := by
  ext w
  obtain ⟨v,rfl⟩ := e.surjective w
  simp only [mem_relabel, mem_univ]

private theorem relabel_columns (e : V ≃ W) {q : ℕ} (K : PaletteGeometry V)
    (P : V → Finset (Fin q)) (a : ℝ) (h : PaletteColourConditions P a K) :
    PaletteColourConditions (fun w => P (e.symm w)) a (relabelGeometry e K) := by
  cases K with
  | ordinary =>
    intro i
    obtain ⟨he, hm⟩ := h i
    constructor
    · have htransfer : ((univ : Finset W).filter (fun w => i ∈ P (e.symm w))).card =
          ((univ : Finset V).filter (fun v => i ∈ P v)).card := by
        rw [← relabel_univ e]
        exact relabel_filter_card e _ (fun v => i ∈ P v)
      rw [htransfer]
      exact he
    · have htransfer : ((univ : Finset W).filter (fun w => i ∉ P (e.symm w))).card =
          ((univ : Finset V).filter (fun v => i ∉ P v)).card := by
        rw [← relabel_univ e]
        exact relabel_filter_card e _ (fun v => i ∉ P v)
      rw [htransfer]
      exact hm
  | bipartite A =>
    intro i
    have hp := relabel_filter_card e A (fun v => i ∈ P v)
    have hpc := relabel_filter_card e Aᶜ (fun v => i ∈ P v)
    have hn := relabel_filter_card e A (fun v => i ∉ P v)
    have hnc := relabel_filter_card e Aᶜ (fun v => i ∉ P v)
    rw [← relabel_complement] at hpc hnc
    rw [hp, hpc, hn, hnc]
    exact h i

end Transfer

private theorem cfsSimple_columns {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (K : PaletteGeometry V) (P : V → Finset (Fin q)) (η : ℝ)
    (h : PaletteColourConditions P (η * K.scale) K) :
    K.toCoreShape.columnConditions P η := by
  cases K with
  | ordinary =>
    intro c
    refine ⟨(h c).1, ?_⟩
    unfold Overfull.CoreShape.requests
    rw [← card_univ, card_sub_filter]
    convert (h c).2 using 4
    rfl
  | bipartite A =>
    intro c
    refine ⟨(h c).1, ?_⟩
    unfold Overfull.CoreShape.requests
    rw [card_sub_filter, card_sub_filter]
    constructor
    · convert (h c).2.1 using 4
      rfl
    · convert (h c).2.2 using 4
      rfl

/-- Chen–Folz–Shan's verified simple-graph palette theorem on arbitrary
finite vertex types and the manuscript's two geometries. -/
theorem simplePrescribedPalette_of_cfs (source : Overfull.PrescribedPaletteTheorem) :
    SimplePrescribedPalette := by
  intro b hb L hodd hL
  obtain ⟨η,hη,M,hM,solve⟩ := source b hb L hodd hL
  refine ⟨η,M,hη,hM,?_⟩
  intro V _ _ G _ K q P hq hsize hgeom hwalk hpal
  let e := Fintype.equivFin V
  let H := G.map e
  let iso : G ≃g H := SimpleGraph.Iso.map e G
  let T := relabelGeometry e K
  let Q (w : Fin (Fintype.card V)) := P (e.symm w)
  have hscale : T.scale = K.scale := relabelGeometry_scale e K
  have hgeom' : T.respects H.Adj := relabelGeometry_respects iso K hgeom
  have hcol : PaletteColourConditions Q (η * T.scale) T := by
    rw [hscale]
    exact relabel_columns e K P _ hpal.colour_limit
  have packed : Overfull.CompletionHypotheses b η L M q H T.toCoreShape Q := by
    refine ⟨hq, T.toCoreShape_fits hgeom' (fun _ _ hh => hh), ?_, ?_, ?_, ?_, ?_⟩
    · rwa [PaletteGeometry.toCoreShape_size, hscale]
    · intro u v huv
      obtain ⟨u,rfl⟩ := e.surjective u
      obtain ⟨v,rfl⟩ := e.surjective v
      have ha : K.admissible u v :=
        (relabelGeometry_admissible e K u v).mp ((PaletteGeometry.toCoreShape_admissible T _ _).mp huv)
      rw [PaletteGeometry.toCoreShape_size, hscale, ← walkCount_eq_finsetWalkLength H]
      change b * (K.scale : ℝ)^(L-1) ≤ (walkCount H.Adj (iso u) L (iso v) : ℝ)
      rw [walkCount_of_iso iso]
      exact hwalk u v ha
    · intro v
      obtain ⟨u,rfl⟩ := e.surjective v
      have hd := iso.degree_eq u
      change (P (e.symm (e u))).card = H.degree (iso u)
      rw [e.symm_apply_apply, hd]
      exact hpal.size u
    · intro v
      rw [PaletteGeometry.toCoreShape_size, hscale]
      exact hpal.vertex_limit (e.symm v)
    · exact cfsSimple_columns T Q η hcol
  obtain ⟨C, hC⟩ := solve (Fintype.card V) q H T.toCoreShape Q packed
  let paint : G.lineGraph.Coloring (Fin q) := SimpleGraph.Coloring.mk
    (fun a => C (iso.lineGraph a)) (fun adj eq => C.valid (iso.lineGraph.map_adj_iff.mpr adj) eq)
  refine ⟨paint, ?_⟩
  intro u c
  have hm (a : G.edgeSet) : e u ∈ (iso.lineGraph a : Sym2 _) ↔ u ∈ (a : Sym2 V) := by
    change e u ∈ Sym2.map e (a : Sym2 V) ↔ _
    simp only [Sym2.mem_map, e.injective.eq_iff, exists_eq_right]
  have hu := hC (e u) c
  change c ∈ Q (e u) ↔ ∃ a : H.edgeSet, e u ∈ (a : Sym2 _) ∧ C a = c at hu
  rw [show Q (e u) = P u by simp [Q]] at hu
  rw [hu]
  constructor
  · rintro ⟨a, ha, hc⟩
    obtain ⟨f,rfl⟩ := iso.lineGraph.surjective a
    exact ⟨f, (hm f).mp ha, hc⟩
  · rintro ⟨f, hf, hc⟩
    exact ⟨iso.lineGraph f, (hm f).mpr hf, hc⟩

theorem simplePrescribedPalette_theorem : SimplePrescribedPalette :=
  simplePrescribedPalette_of_cfs Overfull.prescribed_palette_theorem

#audit_mathlib_axioms simplePrescribedPalette_of_cfs
#audit_mathlib_axioms simplePrescribedPalette_theorem

end Stiebitz
