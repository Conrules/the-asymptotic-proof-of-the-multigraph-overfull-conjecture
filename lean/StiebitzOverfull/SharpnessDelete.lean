import StiebitzOverfull.SharpnessContraction

/-! Deleting the exceptional singleton from the nonregular Petersen expansion. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E : Type} (G : Multigraph V E) (r : V)

abbrev SurvivingVertex := {v : V // v ≠ r}
abbrev SurvivingCopy := {e : E // ¬ G.Incides r e}

def deleteVertex : Multigraph (SurvivingVertex r) (G.SurvivingCopy r) where
  tail e := ⟨G.tail e.val, fun h => e.property (Or.inl h)⟩
  head e := ⟨G.head e.val, fun h => e.property (Or.inr h)⟩
  loopless e h := G.loopless e.val (congrArg Subtype.val h)

def deleteEmbedding : (G.deleteVertex r).Embedding G where
  vertex := ⟨Subtype.val, Subtype.val_injective⟩
  edge := ⟨Subtype.val, Subtype.val_injective⟩
  tail_eq _ := rfl
  head_eq _ := rfl

theorem delete_incides_iff (v : SurvivingVertex r) (e : G.SurvivingCopy r) :
    (G.deleteVertex r).Incides v e ↔ G.Incides v.val e.val := by
  constructor
  · exact fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)
  · exact fun h => h.imp Subtype.ext Subtype.ext

theorem delete_hasEndpoints_iff (v w : SurvivingVertex r) (e : G.SurvivingCopy r) :
    (G.deleteVertex r).HasEndpoints v w e ↔ G.HasEndpoints v.val w.val e.val := by
  constructor
  · exact fun h => h.imp
      (fun he => ⟨congrArg Subtype.val he.1, congrArg Subtype.val he.2⟩)
      (fun he => ⟨congrArg Subtype.val he.1, congrArg Subtype.val he.2⟩)
  · exact fun h => h.imp (fun he => ⟨Subtype.ext he.1, Subtype.ext he.2⟩)
      (fun he => ⟨Subtype.ext he.1, Subtype.ext he.2⟩)

variable [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype E] in
theorem order_delete : (G.deleteVertex r).order = G.order - 1 := by
  change Fintype.card (SurvivingVertex r) = Fintype.card V - 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

omit [Fintype V] in
theorem card_delete_copies : Fintype.card (G.SurvivingCopy r) = Fintype.card E - G.degree r := by
  change Fintype.card {e : E // ¬ G.Incides r e} = Fintype.card E - _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype]
  rfl

omit [Fintype V] in
theorem oddCapacity_delete {q : ℕ} (h : G.OddCapacity q) : (G.deleteVertex r).OddCapacity q := by
  intro S hS
  let Vmap := (G.deleteEmbedding r).vertex
  let Emap := (G.deleteEmbedding r).edge
  have hsub : ((G.deleteVertex r).insideEdges S).map Emap ⊆ G.insideEdges (S.map Vmap) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    have hmem := (G.deleteVertex r).mem_insideEdges.mp he'
    exact G.mem_insideEdges.mpr ⟨Finset.mem_map.mpr ⟨_, hmem.1, rfl⟩,
      Finset.mem_map.mpr ⟨_, hmem.2, rfl⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  have hcap := h (S.map Vmap) (by rwa [Finset.card_map])
  rw [Finset.card_map] at hcap
  exact (Nat.mul_le_mul_left 2 hcard).trans hcap

omit [Fintype V] in
theorem multiplicity_delete (v w : SurvivingVertex r) :
    (G.deleteVertex r).multiplicity v w = G.multiplicity v.val w.val := by
  let Emap := (G.deleteEmbedding r).edge
  have he : ((G.deleteVertex r).edgesBetween v w).map Emap = G.edgesBetween v.val w.val := by
    ext e
    constructor
    · intro he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      exact G.mem_edgesBetween.mpr ((G.delete_hasEndpoints_iff r v w e').mp
        ((G.deleteVertex r).mem_edgesBetween.mp he'))
    · intro he
      have h := G.mem_edgesBetween.mp he
      have hs : ¬ G.Incides r e := by
        intro hi
        rcases h with ⟨ht,hh⟩ | ⟨ht,hh⟩
        · exact hi.elim (fun ht' => v.property (ht.symm.trans ht'))
            (fun hh' => w.property (hh.symm.trans hh'))
        · exact hi.elim (fun ht' => w.property (ht.symm.trans ht'))
            (fun hh' => v.property (hh.symm.trans hh'))
      refine Finset.mem_map.mpr ⟨⟨e,hs⟩, ?_, rfl⟩
      exact (G.deleteVertex r).mem_edgesBetween.mpr ((G.delete_hasEndpoints_iff r v w _).mpr h)
  simpa [multiplicity] using congrArg Finset.card he

omit [Fintype V] in
private theorem card_old_incident (v : SurvivingVertex r) :
    (G.deleteVertex r).degree v =
      ((G.incidentEdges v.val).filter (fun e => ¬ G.Incides r e)).card := by
  let Emap := (G.deleteEmbedding r).edge
  have hmap : ((G.deleteVertex r).incidentEdges v).map Emap =
      (G.incidentEdges v.val).filter (fun e => ¬ G.Incides r e) := by
    ext e
    constructor
    · intro he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_filter.mpr ⟨G.mem_incidentEdges.mpr
        ((G.delete_incides_iff r v f).mp ((G.deleteVertex r).mem_incidentEdges.mp hf)), f.property⟩
    · intro he
      obtain ⟨hv, hr⟩ := Finset.mem_filter.mp he
      refine Finset.mem_map.mpr ⟨⟨e,hr⟩, ?_, rfl⟩
      exact (G.deleteVertex r).mem_incidentEdges.mpr ((G.delete_incides_iff r v _).mpr (G.mem_incidentEdges.mp hv))
  rw [degree, ← Finset.card_map (f := Emap) (s := (G.deleteVertex r).incidentEdges v), hmap]

omit [Fintype V] in
/-- The deleted copies at a surviving vertex are exactly the difference in degrees. -/
theorem delete_degree_add_lost (v : SurvivingVertex r) :
    (G.deleteVertex r).degree v +
      ((G.incidentEdges v.val).filter (G.Incides r)).card = G.degree v.val := by
  rw [G.card_old_incident r v, add_comm]
  exact Finset.card_filter_add_card_filter_not (G.Incides r)

omit [Fintype V] in
theorem degree_delete_le (v : SurvivingVertex r) : (G.deleteVertex r).degree v ≤ G.degree v.val := by
  have := G.delete_degree_add_lost r v
  omega

omit [Fintype V] in
/-- The degree is preserved when the removed vertex is not a neighbour. -/
theorem degree_delete_of_no_edge (v : SurvivingVertex r)
    (h : ∀ e, ¬ G.HasEndpoints r v.val e) : (G.deleteVertex r).degree v = G.degree v.val := by
  have hzero : ((G.incidentEdges v.val).filter (G.Incides r)).card = 0 := by
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hv, hr⟩ := Finset.mem_filter.mp he
    have hi := G.mem_incidentEdges.mp hv
    apply h e
    rcases hr with hrt | hrh <;> rcases hi with hvt | hvh
    · exact False.elim (v.property (hvt.symm.trans hrt))
    · exact Or.inl ⟨hrt, hvh⟩
    · exact Or.inr ⟨hvt, hrh⟩
    · exact False.elim (v.property (hvh.symm.trans hrh))
  have hd := G.delete_degree_add_lost r v
  omega

end Stiebitz.Multigraph

