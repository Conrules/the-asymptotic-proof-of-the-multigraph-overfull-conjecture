import StiebitzOverfull.BoundaryRestoreStars
import StiebitzOverfull.RegularGreedy
import StiebitzOverfull.RegularizationCounting
import StiebitzOverfull.RegularPaletteEstimates

/-! Colour a graph supported by a small vertex cover by first colouring its
internal edges and then filling its crossing stars. -/

namespace Stiebitz

open Finset
open scoped Classical

/-- Hall's criterion for a rectangular list of slots. The available palette
may be larger than the number of slots. -/
theorem exists_dense_assignment {I C : Type} [Fintype I] [Fintype C]
    (bad : I → C → Prop) (hsize : Fintype.card I ≤ Fintype.card C)
    (hleft : ∀ i, 2 * (univ.filter (bad i)).card < Fintype.card C)
    (hright : ∀ c, 2 * (univ.filter (fun i => bad i c)).card < Fintype.card C) :
    ∃ f : I ↪ C, ∀ i, ¬ bad i (f i) := by
  classical
  have hall (S : Finset I) : S.card ≤ (univ.filter (fun c => ∃ i ∈ S, ¬ bad i c)).card := by
    let N := univ.filter (fun c => ∃ i ∈ S, ¬ bad i c)
    change S.card ≤ N.card
    by_cases hs : 2 * S.card ≤ Fintype.card C
    · by_cases hnon : S.Nonempty
      · obtain ⟨i, hi⟩ := hnon
        have hsub : univ.filter (fun c => ¬ bad i c) ⊆ N :=
          fun c hc => mem_filter.mpr ⟨mem_univ _, ⟨i, hi, (mem_filter.mp hc).2⟩⟩
        have h := card_le_card hsub
        have hleft' := hleft i
        have hsizes := card_filter_add_card_filter_not (s := (univ : Finset C)) (p := bad i)
        rw [card_univ] at hsizes
        omega
      · simp [not_nonempty_iff_eq_empty.mp hnon]
    · have hN : N = univ := by
        ext c
        simp only [mem_univ, iff_true]
        by_contra hc
        have hbad : S ⊆ univ.filter (fun i => bad i c) := by
          intro i hi
          exact mem_filter.mpr ⟨mem_univ _, by by_contra h; exact hc (mem_filter.mpr ⟨mem_univ _, ⟨i, hi, h⟩⟩)⟩
        have h := card_le_card hbad
        have hright' := hright c
        omega
      rw [hN, card_univ]
      exact (card_le_univ S).trans hsize
  obtain ⟨f, hf, ha⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective (fun i c => ¬ bad i c)).mp hall
  exact ⟨⟨f, hf⟩, ha⟩

namespace Multigraph

variable {V E : Type} [DecidableEq V] (G : Multigraph V E)

variable [DecidableEq E]

/-- Restore a star using a subset of the available colours at its centre. -/
theorem ColouringOn.extend_star_of_room {A S : Finset E} {q : ℕ} (C : G.ColouringOn A q) (u : V)
    (star : ∀ e ∈ S, G.Incides u e) (hdis : Disjoint A S)
    (P : Finset (Fin q)) (hcard : S.card ≤ P.card) (hcentre : Disjoint (C.coloursAt u) P)
    (hleft : ∀ e : ↥S,
      2 * (univ.filter (fun i : ↥P => (i : Fin q) ∈ C.coloursAt (G.oppositeEndpoint u e))).card < P.card)
    (hright : ∀ i : ↥P,
      2 * (univ.filter (fun e : ↥S => (i : Fin q) ∈ C.coloursAt (G.oppositeEndpoint u e))).card < P.card) :
    Nonempty (G.ColouringOn (A ∪ S) q) := by
  let bad (e : ↥S) (i : ↥P) := (i : Fin q) ∈ C.coloursAt (G.oppositeEndpoint u e)
  have hcard' : Fintype.card ↥S ≤ Fintype.card ↥P := by simpa using hcard
  obtain ⟨f, hf⟩ := exists_dense_assignment bad hcard'
    (fun e => by simpa only [Fintype.card_coe, bad] using hleft e)
    (fun i => by simpa only [Fintype.card_coe, bad] using hright i)
  let D : G.ColouringOn S q := ⟨fun e => (f e).val,
    fun {e t} hne _ h => hne (f.injective (Subtype.ext h))⟩
  have hpal (v : V) : Disjoint (C.coloursAt v) (D.coloursAt v) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨e, he, rfl⟩ := D.mem_coloursAt.mp hj
    rcases (G.incides_iff_centre_or_opposite (star _ e.property) v).mp he with rfl | rfl
    · exact disjoint_left.mp hcentre hi (f e).property
    · exact hf e hi
  exact ⟨C.merge D hdis hpal⟩

variable [Fintype V] [Fintype E]

omit [Fintype E] [DecidableEq E] in
private theorem ColouringOn.low_shore_coverage_le {A : Finset E} {q : ℕ} (C : G.ColouringOn A q)
    (O : Finset V) (hcover : ∀ e : E, G.tail e ∈ O ∨ G.head e ∈ O) (i : Fin q) :
    C.coveredCount i Oᶜ ≤ O.card := by
  have h : (C.colourGraph i).insideEdges Oᶜ = ∅ := by
    ext e
    simp only [(C.colourGraph i).mem_insideEdges, mem_compl, notMem_empty, iff_false]
    intro he
    exact (hcover e.val.val).elim he.1 he.2
  have hc : C.coveredCount i Oᶜ ≤ C.coveredCount i O := by
    unfold ColouringOn.coveredCount
    rw [C.card_covered, C.card_covered, h, card_empty, Nat.mul_zero, Nat.zero_add,
      (C.colourGraph i).cutEdges_compl]
    exact Nat.le_add_left _ _
  exact hc.trans (card_le_card (filter_subset _ _))

private theorem filtered_subtype_card_le {I : Type} [DecidableEq I] (S T : Finset I) :
    ((univ : Finset ↥S).filter (fun i => i.val ∈ T)).card ≤ T.card := by
  let incl : ↥S ↪ I := Function.Embedding.subtype _
  have h : (((univ : Finset ↥S).filter (fun i => i.val ∈ T)).map incl) ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  exact (card_map _).symm.trans_le (card_le_card h)

set_option maxHeartbeats 700000 in
/-- If a small vertex cover meets every edge, first colour its internal edges,
then give each crossing star distinct colours unused at its centre. -/
theorem colourable_of_small_vertex_cover {q μ d : ℕ} (O : Finset V)
    (hcover : ∀ e : E, G.tail e ∈ O ∨ G.head e ∈ O)
    (hq : G.maxDegree ≤ q) (hμ : G.maxMultiplicity ≤ μ)
    (hlow : ∀ v ∉ O, G.degree v ≤ d)
    (hsmall : 2 * max d (μ * O.card) + μ * O.card < q) :
    G.EdgeColorable q := by
  classical
  let Y := G.insideEdges O
  let star (v : V) := (G.cutEdges O) ∩ G.incidentEdges v
  let part (T : Finset V) := Y ∪ T.biUnion star
  have hYdeg (v : V) (hv : v ∈ O) : (G.onEdges Y).degree v ≤ μ * O.card := by
    have h := G.sum_multiplicity_le_of_mem hμ hv
    rw [G.onEdges_degree, ← G.induce_degree O ⟨v, hv⟩, Multigraph.degree_eq_sum_multiplicity]
    simp_rw [G.induce_multiplicity]
    rw [O.sum_coe_sort]
    exact h.trans (Nat.mul_le_mul_left μ (Nat.sub_le _ _))
  have hstar (u : V) (hu : u ∈ O) (e : E) :
      e ∈ star u ↔ G.Incides u e ∧ e ∉ Y := by
    rw [mem_inter, G.mem_cutEdges, G.mem_incidentEdges]
    simp only [Y, G.mem_insideEdges]
    constructor
    · rintro ⟨he, hu⟩
      exact ⟨hu, fun h => he.elim (fun he => he.2 h.2) (fun he => he.1 h.1)⟩
    · rintro ⟨he, hY⟩
      refine ⟨?_, he⟩
      rcases he with he | he
      · exact Or.inl ⟨he ▸ hu, fun hh => hY ⟨he ▸ hu, hh⟩⟩
      · exact Or.inr ⟨fun ht => hY ⟨ht, he ▸ hu⟩, he ▸ hu⟩
  have hsne (u v : V) (hu : u ∈ O) (hv : v ∈ O) (hne : u ≠ v) :
      Disjoint (star u) (star v) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨hi, hY⟩ := (hstar u hu e).mp h₁
    have hv' := ((hstar v hv e).mp h₂).1
    apply hY
    apply G.mem_insideEdges.mpr
    rcases hi with he | he <;> rcases hv' with hf | hf
    · exact (hne (he.symm.trans hf)).elim
    · exact ⟨he ▸ hu, hf ▸ hv⟩
    · exact ⟨hf ▸ hv, he ▸ hu⟩
    · exact (hne (he.symm.trans hf)).elim
  have hlowOpp (u : V) (hu : u ∈ O) (e : E) (he : e ∈ star u) :
      G.oppositeEndpoint u e ∉ O := by
    obtain ⟨hinc, hnot⟩ := (hstar u hu e).mp he
    intro hv
    apply hnot
    apply G.mem_insideEdges.mpr
    rcases hinc with ht | hh
    · exact ⟨ht ▸ hu, by simpa [oppositeEndpoint, ht] using hv⟩
    · have ht : G.tail e ≠ u := fun h => G.loopless e (h.trans hh.symm)
      exact ⟨by simpa [oppositeEndpoint, ht] using hv, hh ▸ hu⟩
  have hpart : ∀ T : Finset V, T ⊆ O → Nonempty (G.ColouringOn (part T) q) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        let C : G.ColouringOn ∅ q :=
          ⟨fun e => (notMem_empty _ e.property).elim, fun {e} => (notMem_empty _ e.property).elim⟩
        obtain ⟨D, _⟩ := C.greedy_insert Y (by omega) (by
          intro e he
          rw [empty_union]
          obtain ⟨ht, hh⟩ := G.mem_insideEdges.mp he
          have h₁ := hYdeg (G.tail e) ht
          have h₂ := hYdeg (G.head e) hh
          have hmax := le_max_right d (μ * O.card)
          omega)
        have hbase : ∅ ∪ Y = part ∅ := by simp [part]
        exact ⟨hbase ▸ D⟩
    | @insert u T huT ih =>
        intro hT
        have hu := hT (mem_insert_self u T)
        have htO := (subset_insert u T).trans hT
        obtain ⟨C⟩ := ih htO
        have hdis : Disjoint (part T) (star u) := by
          apply disjoint_left.mpr
          intro e he he'
          rcases mem_union.mp he with he | he
          · exact ((hstar u hu e).mp he').2 he
          · obtain ⟨v, hv, hev⟩ := mem_biUnion.mp he
            exact disjoint_left.mp (hsne v u (htO hv) hu (fun h => huT (h ▸ hv))) hev he'
        have hdeg : (G.onEdges (part T)).degree u = (G.onEdges Y).degree u := by
          rw [G.onEdges_degree, G.onEdges_degree]
          apply congrArg Finset.card
          ext e
          simp only [mem_inter, part, mem_union]
          refine ⟨fun h => ⟨h.1, h.2.resolve_right ?_⟩, fun h => ⟨h.1, Or.inl h.2⟩⟩
          intro hc
          obtain ⟨v, hv, hev⟩ := mem_biUnion.mp hc
          have hy : e ∉ Y := ((hstar v (htO hv) e).mp hev).2
          exact disjoint_left.mp hdis (mem_union_right _ hc)
            ((hstar u hu e).mpr ⟨G.mem_incidentEdges.mp h.1, hy⟩)
        let P := (C.coloursAt u)ᶜ
        have hP : P.card = q - (G.onEdges Y).degree u := by
          change (C.coloursAt u)ᶜ.card = _
          rw [C.card_unused, hdeg]
        have hPge : q - μ * O.card ≤ P.card := by rw [hP]; exact Nat.sub_le_sub_left (hYdeg u hu) _
        have hcard : (star u).card ≤ P.card := by
          have hstarEq : star u = G.incidentEdges u \ Y := by
            ext e
            simp only [hstar u hu, mem_sdiff, G.mem_incidentEdges]
          rw [hP, hstarEq, card_sdiff, G.onEdges_degree]
          rw [inter_comm Y]
          exact Nat.sub_le_sub_right ((G.degree_le_maxDegree u).trans hq) _
        have hmax' : 2 * max d (μ * O.card) < P.card := by omega
        have hleft (e : ↥(star u)) :
            2 * (univ.filter (fun i : ↥P => (i : Fin q) ∈ C.coloursAt (G.oppositeEndpoint u e))).card < P.card := by
          have h := filtered_subtype_card_le P (C.coloursAt (G.oppositeEndpoint u e))
          rw [C.card_coloursAt] at h
          have hop := (G.onEdges_degree_le (part T) _).trans (hlow _ (hlowOpp u hu e e.property))
          have hd := le_max_left d (μ * O.card)
          omega
        have hright (i : ↥P) :
            2 * (univ.filter (fun e : ↥(star u) => (i : Fin q) ∈ C.coloursAt (G.oppositeEndpoint u e))).card < P.card := by
          let S := Oᶜ.filter (fun v => (i : Fin q) ∈ C.coloursAt v)
          have heq : (univ.filter (fun e : ↥(star u) => (i : Fin q) ∈ C.coloursAt (G.oppositeEndpoint u e))) =
              univ.filter (fun e : ↥(star u) => G.oppositeEndpoint u e ∈ S) := by
            ext e
            simp [S, hlowOpp u hu e e.property]
          have hb := G.opposite_in_set_card_le (fun e he => ((hstar u hu e).mp he).1) hμ S
          have hs : S.card ≤ O.card := C.low_shore_coverage_le G O hcover i
          have hmul := Nat.mul_le_mul_right μ hs
          rw [heq]
          have hm := le_max_right d (μ * O.card)
          rw [Nat.mul_comm O.card μ] at hmul
          omega
        obtain ⟨D⟩ := C.extend_star_of_room G u (fun e he => ((hstar u hu e).mp he).1)
          hdis P hcard disjoint_compl_right hleft hright
        have hunion : part T ∪ star u = part (insert u T) := by
          simp only [part, biUnion_insert]
          ac_rfl
        exact ⟨hunion ▸ D⟩
  obtain ⟨C⟩ := hpart O Subset.rfl
  have hwhole : part O = univ := by
    apply eq_univ_of_forall
    intro e
    by_cases he : e ∈ Y
    · exact mem_union_left _ he
    · rcases hcover e with h | h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_, h, (hstar _ h _).mpr ⟨Or.inl rfl, he⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_, h, (hstar _ h _).mpr ⟨Or.inr rfl, he⟩⟩)
  exact C.whole hwhole

end Multigraph

end Stiebitz
