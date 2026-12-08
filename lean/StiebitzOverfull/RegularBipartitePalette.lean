import StiebitzOverfull.RegularBipartiteArithmetic
import StiebitzOverfull.RegularSeedGreedy

/-! The local palette input for a bipartite block, preserving both sides under
the exact edge-copy inclusion into the graph being coloured. -/

namespace Stiebitz

open Finset

namespace Multigraph.ExactInclusion

variable {V E W F : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F]
  {G : Multigraph V E} {H : Multigraph W F} {q : ℕ} {A : Finset E}

omit [Fintype V] in
/-- With the actual bipartite block as the remaining edge set, coverage balance
on its two shores gives equal occurrences in their unused palettes. -/
theorem bipartite_palette_conditions_of_remaining {T : Finset E} (I : H.ExactInclusion G T)
    (C : G.ColouringOn A q) (B : Finset W) (L R : Finset V)
    (hL : B.map I.vertex = L) (hR : Bᶜ.map I.vertex = R)
    (hdegree : ∀ u, G.degree (I.vertex u) = q)
    (hremaining : ∀ u, (G.onEdges Aᶜ).degree (I.vertex u) = (G.onEdges T).degree (I.vertex u))
    (vertexLimit colourLimit : ℝ)
    (hvertex : ∀ u, ((G.onEdges A).degree (I.vertex u) : ℝ) ≤ vertexLimit)
    (hbal : ∀ i, (C.coveredCount i L : ℤ) - C.coveredCount i R = (L.card : ℤ) - R.card)
    (hLlim : ∀ i, (C.coveredCount i L : ℝ) ≤ colourLimit)
    (hRlim : ∀ i, (C.coveredCount i R : ℝ) ≤ colourLimit) :
    PaletteConditions H.degree (fun u => (C.coloursAt (I.vertex u))ᶜ) (.bipartite B)
      vertexLimit colourLimit := by
  have hcount (S : Finset W) (P : V → Prop) [DecidablePred P] :
      (S.filter (fun u => P (I.vertex u))).card = ((S.map I.vertex).filter P).card := by
    rw [filter_map, card_map]
    apply congrArg Finset.card
    ext u
    simp
  refine ⟨fun u => ?_, fun u => ?_, fun i => ?_⟩
  · exact (C.card_unused_eq_remaining_degree_at (hdegree u)).trans
      ((hremaining u).trans (I.degree_eq u).symm)
  · rw [card_compl, Fintype.card_fin,
      Nat.sub_sub_self (by simpa using (card_le_univ (C.coloursAt (I.vertex u)))), C.card_coloursAt]
    exact hvertex u
  · simp only [mem_compl, not_not]
    rw [hcount B (fun v => i ∉ C.coloursAt v), hcount Bᶜ (fun v => i ∉ C.coloursAt v),
      hcount B (fun v => i ∈ C.coloursAt v), hcount Bᶜ (fun v => i ∈ C.coloursAt v), hL, hR]
    refine ⟨?_, hLlim i, hRlim i⟩
    have hLcount := Finset.card_filter_add_card_filter_not
      (s := L) (p := fun v => i ∈ C.coloursAt v)
    have hRcount := Finset.card_filter_add_card_filter_not
      (s := R) (p := fun v => i ∈ C.coloursAt v)
    have hb := hbal i
    unfold ColouringOn.coveredCount at hb
    omega

omit [Fintype V] in
theorem bipartite_palette_conditions (I : H.ExactInclusion G Aᶜ)
    (C : G.ColouringOn A q) (B : Finset W) (L R : Finset V)
    (hL : B.map I.vertex = L) (hR : Bᶜ.map I.vertex = R)
    (hdegree : ∀ u, G.degree (I.vertex u) = q) (vertexLimit colourLimit : ℝ)
    (hvertex : ∀ u, ((G.onEdges A).degree (I.vertex u) : ℝ) ≤ vertexLimit)
    (hbal : ∀ i, (C.coveredCount i L : ℤ) - C.coveredCount i R = (L.card : ℤ) - R.card)
    (hLlim : ∀ i, (C.coveredCount i L : ℝ) ≤ colourLimit)
    (hRlim : ∀ i, (C.coveredCount i R : ℝ) ≤ colourLimit) :
    PaletteConditions H.degree (fun u => (C.coloursAt (I.vertex u))ᶜ) (.bipartite B)
      vertexLimit colourLimit :=
  I.bipartite_palette_conditions_of_remaining C B L R hL hR hdegree (fun _ => rfl) vertexLimit colourLimit
    hvertex hbal hLlim hRlim

end Multigraph.ExactInclusion

namespace CoverCell

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (cell : Finset (DoubleVertex V)) (G : Multigraph V E)
variable (hd : Disjoint (side cell false) (side cell true))

omit [DecidableEq E] in
theorem bipartiteVertex_map_left :
    (bipartiteLeft cell).map (bipartiteExactInclusion cell G hd).vertex = side cell false := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    cases w with
    | inl u => exact u.property
    | inr u => exact (bipartiteLeft_not_inr cell u hw).elim
  · intro hv
    exact Finset.mem_map.mpr ⟨.inl ⟨v, hv⟩, bipartiteLeft_inl cell _, rfl⟩

omit [DecidableEq E] in
theorem bipartiteVertex_map_right :
    (bipartiteLeft cell)ᶜ.map (bipartiteExactInclusion cell G hd).vertex = side cell true := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    cases w with
    | inl u => exact ((Finset.mem_compl.mp hw) (bipartiteLeft_inl cell u)).elim
    | inr u => exact u.property
  · intro hv
    exact Finset.mem_map.mpr ⟨.inr ⟨v, hv⟩, Finset.mem_compl.mpr (bipartiteLeft_not_inr cell _), rfl⟩

include hd in
theorem bipartiteBlock_maxMultiplicity_le :
    (bipartiteBlock cell G).maxMultiplicity ≤ G.maxMultiplicity := by
  apply ((bipartiteBlock cell G).maxMultiplicity_le_iff _).mpr
  rintro (u | u) (v | v)
  · simp [bipartiteBlock_multiplicity_left cell G hd]
  · rw [bipartiteBlock_multiplicity_cross cell G hd]
    exact G.multiplicity_le_maxMultiplicity _ _
  · rw [(bipartiteBlock cell G).multiplicity_comm, bipartiteBlock_multiplicity_cross cell G hd]
    exact G.multiplicity_le_maxMultiplicity _ _
  · simp [bipartiteBlock_multiplicity_right cell G hd]

end CoverCell

end Stiebitz
