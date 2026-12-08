import StiebitzOverfull.SharpnessFamilies
import StiebitzOverfull.SharpnessRestore

/-! The nonregular example obtained by deleting the exceptional outer vertex. -/

open scoped Classical

namespace Stiebitz.Petersen

variable (μ s : ℕ) (hμ : 0 < μ) (hs : Odd s) (hs3 : 3 ≤ s)

noncomputable def partialRoot : (expansion μ s false hμ hs hs3).Vertex :=
  (expansion μ s false hμ hs hs3).vertex 0 0

noncomputable def generalExample :=
  (expansion μ s false hμ hs hs3).graph.deleteVertex (partialRoot μ s hμ hs hs3)

private theorem retained_index_ne_zero
    (v : Multigraph.SurvivingVertex (partialRoot μ s hμ hs hs3)) :
    v.val.1 ≠ 0 := by
  intro hv
  rcases v with ⟨⟨i,x⟩, hi⟩
  dsimp at hv
  subst i
  apply hi
  have : Subsingleton (ZMod ((expansion μ s false hμ hs hs3).size 0)) := by
    change Subsingleton (ZMod 1)
    infer_instance
  exact congrArg ((expansion μ s false hμ hs hs3).vertex 0) (Subsingleton.elim x 0)

private theorem zero_seven_not_endpoints : ∀ p : Position,
    ¬ ((tail p = 0 ∧ head p = 7) ∨ (tail p = 7 ∧ head p = 0)) := by decide

private theorem removed_not_neighbor_seven :
    ∀ f, ¬ (expansion μ s false hμ hs hs3).graph.HasEndpoints
      (partialRoot μ s hμ hs hs3) ((expansion μ s false hμ hs hs3).vertex 7 0) f := by
  intro f hf
  let D := expansion μ s false hμ hs hs3
  have hne : (partialRoot μ s hμ hs hs3).1 ≠ (D.vertex 7 0).1 := by
    change (0 : Vertex) ≠ 7
    decide
  obtain ⟨e, _, he⟩ := D.external_of_across hne ⟨f,hf⟩
  exact zero_seven_not_endpoints e.1 he

set_option maxHeartbeats 0 in
/-- The full general witness in the paper's sharpness appendix. -/
theorem general_sharpness_example :
    let G := generalExample μ s hμ hs hs3
    G.order = 4 * s + 5 ∧ G.maxDegree = μ * s ∧ G.maxMultiplicity = μ ∧
    G.OddCapacity (μ * s) ∧ G.chromaticIndex = μ * s + 1 := by
  let D := expansion μ s false hμ hs hs3
  let r := partialRoot μ s hμ hs hs3
  let H := D.graph.deleteVertex r
  change H.order = 4*s+5 ∧ H.maxDegree = μ*s ∧ H.maxMultiplicity = μ ∧
    H.OddCapacity (μ*s) ∧ H.chromaticIndex = μ*s+1
  have horder : D.graph.order = 4*s+6 := expansion_order μ s false hμ hs hs3
  have hreg := expansion_regular μ s false hμ hs hs3
  have hcap := D.graph.oddCapacity_delete r (expansion_capacity μ s false hμ hs hs3)
  refine ⟨?_, ?_, ?_, hcap, ?_⟩
  · change (D.graph.deleteVertex r).order = _
    rw [D.graph.order_delete r, horder]
    omega
  · apply le_antisymm
    · exact (H.maxDegree_le_iff _).mpr (fun v => (D.graph.degree_delete_le r v).trans (hreg v.val).le)
    · let v : Multigraph.SurvivingVertex r := ⟨D.vertex 7 0, by
        intro hv
        have h : (7 : Vertex) = 0 := congrArg Sigma.fst hv
        exact (by decide : (7 : Vertex) ≠ 0) h⟩
      have heq := D.graph.degree_delete_of_no_edge r v (removed_not_neighbor_seven μ s hμ hs hs3)
      exact ((hreg v.val).symm.trans heq.symm).le.trans (H.degree_le_maxDegree v)
  · apply le_antisymm
    · apply (H.maxMultiplicity_le_iff μ).mpr
      intro v w
      change (D.graph.deleteVertex r).multiplicity v w ≤ μ
      rw [D.graph.multiplicity_delete r v w]
      exact expansion_multiplicity_le μ s false hμ hs hs3
        (Or.inr ⟨retained_index_ne_zero μ s hμ hs hs3 v,
          retained_index_ne_zero μ s hμ hs hs3 w⟩)
    · obtain ⟨x,y,hx,hy,hm⟩ := expansion_blockOne_attains μ s false hμ hs hs3
      have hx' : x ≠ r := by
        intro he
        have h : x.1 = 0 := congrArg Sigma.fst he
        exact (by decide : (1 : Vertex) ≠ 0) (hx.symm.trans h)
      have hy' : y ≠ r := by
        intro he
        have h : y.1 = 0 := congrArg Sigma.fst he
        exact (by decide : (1 : Vertex) ≠ 0) (hy.symm.trans h)
      have hmul := D.graph.multiplicity_delete r ⟨x,hx'⟩ ⟨y,hy'⟩
      exact (hmul.trans hm).symm.le.trans (H.multiplicity_le_maxMultiplicity ⟨x,hx'⟩ ⟨y,hy'⟩)
  · have hu : H.EdgeColorable (μ*s+1) :=
      (D.graph.deleteEmbedding r).edgeColorable (expansion_colorable_upper μ s false hμ hs hs3)
    have hl : ¬ H.EdgeColorable (μ*s) := by
      intro hc
      have heven : Even D.graph.order := ⟨2*s+3, by rw [horder]; omega⟩
      exact expansion_not_colorable μ s false hμ hs hs3
        (D.graph.edgeColorable_of_delete_even_regular r hreg heven hc)
    have hu' := H.edgeColorable_iff_chromaticIndex_le.mp hu
    have hl' : ¬ H.chromaticIndex ≤ μ*s := fun h => hl (H.edgeColorable_iff_chromaticIndex_le.mpr h)
    omega

end Stiebitz.Petersen

