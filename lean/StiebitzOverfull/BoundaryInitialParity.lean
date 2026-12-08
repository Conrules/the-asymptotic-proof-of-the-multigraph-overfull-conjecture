import StiebitzOverfull.RegularPaletteEstimates
import StiebitzOverfull.BoundaryInitialBridge
import StiebitzOverfull.BoundaryContracts

/-! Initial marked colours and the parity of coverage after passing to the boundary. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V W E I : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype E] [Fintype I] {G : Multigraph V E} {H : Multigraph W I} {q : ℕ}
  {A : Finset E} {B : Finset I}

/-- The original copies of a monochromatic cut. -/
def ColouringOn.crossingColourCopies (C : G.ColouringOn A q) (S : Finset V) (a : Fin q) : Finset E :=
  ((C.colourGraph a).cutEdges S).map ((Function.Embedding.subtype _).trans (Function.Embedding.subtype _))

theorem ColouringOn.mem_crossingColourCopies (C : G.ColouringOn A q) (S : Finset V) (a : Fin q) {e : E} :
    e ∈ C.crossingColourCopies S a ↔ e ∈ G.cutEdges S ∧ ∃ h : e ∈ A, C.colour ⟨e, h⟩ = a := by
  rw [crossingColourCopies, mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨G.mem_cutEdges.mpr ((C.colourGraph a).mem_cutEdges.mp hf),
      f.val.property, (mem_filter.mp f.property).2⟩
  · rintro ⟨he, ha, hcol⟩
    exact ⟨⟨⟨e, ha⟩, mem_filter.mpr ⟨mem_univ _, hcol⟩⟩,
      (C.colourGraph a).mem_cutEdges.mpr (G.mem_cutEdges.mp he), rfl⟩

omit [Fintype E] in
theorem ColouringOn.coveredCount_mod_two (C : G.ColouringOn A q) (S : Finset V) (a : Fin q) :
    C.coveredCount a S % 2 = (C.crossingColourCopies S a).card % 2 := by
  unfold coveredCount crossingColourCopies
  rw [card_map, C.card_covered]
  omega

/-- Keeping the monochromatic copies crossing a shore preserves its coverage
parity. The edge inclusion may change the vertex type by detaching endpoints. -/
theorem ColouringOn.covered_parity_of_cut_transfer (C : G.ColouringOn A q) (D : H.ColouringOn B q)
    (ι : I ↪ E) (S : Finset V) (T : Finset W) (a : Fin q)
    (hcut : ∀ f, f ∈ H.cutEdges T ↔ ι f ∈ G.cutEdges S)
    (hcover : ∀ e ∈ G.cutEdges S, ∃ f, ι f = e)
    (hcolour : ∀ f, (∃ h : f ∈ B, D.colour ⟨f, h⟩ = a) ↔
      ∃ h : ι f ∈ A, C.colour ⟨ι f, h⟩ = a) :
    D.coveredCount a T % 2 = C.coveredCount a S % 2 := by
  have heq : (D.crossingColourCopies T a).map ι = C.crossingColourCopies S a := by
    ext e
    rw [mem_map, C.mem_crossingColourCopies]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨hc, hd⟩ := (D.mem_crossingColourCopies T a).mp hf
      exact ⟨(hcut f).mp hc, (hcolour f).mp hd⟩
    · rintro ⟨he, hc⟩
      obtain ⟨f, rfl⟩ := hcover e he
      exact ⟨f, (D.mem_crossingColourCopies T a).mpr ⟨(hcut f).mpr he, (hcolour f).mpr hc⟩, rfl⟩
  rw [D.coveredCount_mod_two, C.coveredCount_mod_two, ← heq, card_map]

section InitialMarks

variable [DecidableEq E] (G : Multigraph V E)

/-- The retained copies in the private-leaf graph omit exactly the removed old edge. -/
theorem privateLeavesRetained_delete (O : Finset V) (e : E) :
    G.privateLeavesRetained q O (univ.erase e) =
      (univ : Finset (G.PrivateLeafCopies q O)).erase (.inl e) := by
  ext f
  cases f with
  | inl f => simp [G.mem_privateLeavesRetained_old]
  | inr f => simp [privateLeavesRetained]

/-- Every old vertex selected for leaf completion has at most the one vacancy
created by the removed edge. All other selected vertices are saturated. -/
theorem ColouringOn.privateLeaf_missing_exact (O : Finset V) (e : E) (hd : G.maxDegree ≤ q)
    (C : (G.withPrivateLeaves q O).ColouringOn (G.privateLeavesRetained q O (univ.erase e)) q)
    {v : V} (hv : v ∈ O) :
    (C.coloursAt (Sum.inl v))ᶜ.card = if G.Incides v e then 1 else 0 := by
  let J := G.withPrivateLeaves q O
  rw [C.card_unused]
  change q - (J.onEdges (G.privateLeavesRetained q O (univ.erase e))).degree (.inl v) = _
  rw [G.privateLeavesRetained_delete, J.onEdges_degree]
  have heq : J.incidentEdges (.inl v) ∩ univ.erase (.inl e) =
      (J.incidentEdges (.inl v)).erase (.inl e) := by
    ext f
    simp
    tauto
  rw [heq]
  have ht : J.degree (.inl v) = q := G.withPrivateLeaves_degree_old O hd hv
  change (J.incidentEdges (.inl v)).card = q at ht
  by_cases hi : G.Incides v e
  · have hm : Sum.inl e ∈ J.incidentEdges (.inl v) := J.mem_incidentEdges.mpr
      (hi.elim (fun h => Or.inl (congrArg Sum.inl h)) (fun h => Or.inr (congrArg Sum.inl h)))
    have hp : 0 < (J.incidentEdges (.inl v)).card := card_pos.mpr ⟨.inl e, hm⟩
    rw [ht] at hp
    rw [if_pos hi, card_erase_of_mem hm, ht]
    omega
  · have hm : Sum.inl e ∉ J.incidentEdges (.inl v) :=
      fun hm => hi ((J.mem_incidentEdges.mp hm).elim
        (fun h => Or.inl (Sum.inl.inj h)) (fun h => Or.inr (Sum.inl.inj h)))
    rw [if_neg hi, erase_eq_of_notMem hm, ht, Nat.sub_self]

/-- Remove at most two colours to cover every selected vertex uniformly
before restricting the colouring to the boundary. -/
theorem ColouringOn.exists_initial_marks (O : Finset V) (e : E) (hd : G.maxDegree ≤ q)
    (C : (G.withPrivateLeaves q O).ColouringOn (G.privateLeavesRetained q O (univ.erase e)) q) :
    ∃ marked : Finset (Fin q), marked.card ≤ 2 ∧
      ∀ v ∈ O, ∀ a ∉ marked, a ∈ C.coloursAt (.inl v) := by
  let missing (v : V) := if v ∈ O then (C.coloursAt (.inl v))ᶜ else ∅
  have hsmall (v : V) : (missing v).card ≤ 1 := by
    by_cases hv : v ∈ O
    · simp only [missing, if_pos hv, C.privateLeaf_missing_exact G O e hd hv]
      split <;> omega
    · simp [missing, hv]
  refine ⟨missing (G.tail e) ∪ missing (G.head e), (card_union_le _ _).trans (by
    have h₁ := hsmall (G.tail e)
    have h₂ := hsmall (G.head e)
    omega), ?_⟩
  intro v hv a ha
  by_cases he : G.Incides v e
  · rcases he with h | h
    · subst v
      exact not_not.mp (fun hm => ha (mem_union_left _ (by simp [missing, hv, hm])))
    · subst v
      exact not_not.mp (fun hm => ha (mem_union_right _ (by simp [missing, hv, hm])))
  · have hc := C.privateLeaf_missing_exact G O e hd hv
    rw [if_neg he, card_eq_zero] at hc
    exact not_not.mp (fun hn => by
      have hm : a ∈ (C.coloursAt (.inl v))ᶜ := mem_compl.mpr hn
      rw [hc] at hm
      exact notMem_empty a hm)

omit [Fintype E] [DecidableEq E] in
/-- Saturation on the label shore gives its target parity, and saturation on
its complement gives the complementary target because matchings cover an
even number of vertices in all. -/
theorem ColouringOn.coveredCount_mod_two_of_saturated_side {S : Finset V}
    (C : G.ColouringOn A q) (a : Fin q) (T : Finset V) (hcover : ∀ v ∈ S, a ∈ C.coloursAt v)
    (hside : T ⊆ S ∨ Tᶜ ⊆ S) :
    C.coveredCount a T % 2 = if T ⊆ S then T.card % 2 else Tᶜ.card % 2 := by
  by_cases ht : T ⊆ S
  · rw [if_pos ht]
    unfold coveredCount
    rw [filter_eq_self.mpr (fun v hv => hcover v (ht hv))]
  · rw [if_neg ht]
    have hc : C.coveredCount a Tᶜ = Tᶜ.card := by
      unfold coveredCount
      rw [filter_eq_self.mpr (fun v hv => hcover v ((hside.resolve_left ht) hv))]
    have h := C.coveredCount_add_compl a T
    rw [hc, C.coveredCount_univ] at h
    omega

end InitialMarks

end Stiebitz.Multigraph
