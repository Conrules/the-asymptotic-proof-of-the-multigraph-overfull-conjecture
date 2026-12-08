import StiebitzOverfull.Counting
import StiebitzOverfull.Critical

/-! Exact palettes of partially coloured multigraphs, and how to assemble them. -/

namespace Stiebitz.Multigraph

variable {V E : Type} (G : Multigraph V E) {q : ℕ}

/-- A proper colouring of a specified set of edge copies of a fixed graph. -/
structure ColouringOn (S : Finset E) (q : ℕ) where
  colour : ↥S → Fin q
  proper : (G.onEdges S).ProperColoring colour

variable [DecidableEq V] {G} {S : Finset E}

/-- The set of colours used at a vertex by a partial colouring. -/
def ColouringOn.coloursAt (C : G.ColouringOn S q) (v : V) : Finset (Fin q) :=
  ((G.onEdges S).incidentEdges v).image C.colour

theorem ColouringOn.mem_coloursAt {C : G.ColouringOn S q} {v : V} {i : Fin q} :
    i ∈ C.coloursAt v ↔ ∃ e : ↥S, G.Incides v e ∧ C.colour e = i := by
  simp [ColouringOn.coloursAt]

theorem ColouringOn.card_coloursAt (C : G.ColouringOn S q) (v : V) :
    (C.coloursAt v).card = (G.onEdges S).degree v := by
  apply Finset.card_image_of_injOn
  intro e he f hf heq
  by_contra hne
  exact C.proper hne ⟨v, (G.onEdges S).mem_incidentEdges.mp he,
    (G.onEdges S).mem_incidentEdges.mp hf⟩ heq

theorem ColouringOn.card_unused (C : G.ColouringOn S q) (v : V) :
    (C.coloursAt v)ᶜ.card = q - (G.onEdges S).degree v := by
  rw [Finset.card_compl, C.card_coloursAt, Fintype.card_fin]

variable [DecidableEq E]

private def mergeColours {A B : Finset E} (C : G.ColouringOn A q) (D : G.ColouringOn B q)
    (e : ↥(A ∪ B)) : Fin q :=
  if h : (e : E) ∈ A then C.colour ⟨e, h⟩
  else D.colour ⟨e, (Finset.mem_union.mp e.property).resolve_left h⟩

/-- Two edge-disjoint partial colourings combine when they have disjoint palettes at
    each shared vertex. This retains the assignments of both partial colourings. -/
def ColouringOn.merge {A B : Finset E} (C : G.ColouringOn A q) (D : G.ColouringOn B q)
    (_hdisj : Disjoint A B) (hpal : ∀ v, Disjoint (C.coloursAt v) (D.coloursAt v)) :
    G.ColouringOn (A ∪ B) q where
  colour := mergeColours C D
  proper := by
    intro e f hne hadj hsame
    unfold mergeColours at hsame
    split at hsame <;> split at hsame
    · rename_i he hf
      exact @C.proper ⟨e, he⟩ ⟨f, hf⟩
        (fun h => hne (Subtype.ext (congrArg (fun x : ↥A => (x : E)) h))) hadj hsame
    · rename_i he hf
      obtain ⟨v, hev, hfv⟩ := hadj
      have hleft : C.colour ⟨e, he⟩ ∈ C.coloursAt v := C.mem_coloursAt.mpr ⟨⟨e, he⟩, hev, rfl⟩
      have hright : C.colour ⟨e, he⟩ ∈ D.coloursAt v := D.mem_coloursAt.mpr
        ⟨⟨f, (Finset.mem_union.mp f.property).resolve_left hf⟩, hfv, hsame.symm⟩
      exact Finset.disjoint_left.mp (hpal v) hleft hright
    · rename_i he hf
      obtain ⟨v, hev, hfv⟩ := hadj
      have hleft : C.colour ⟨f, hf⟩ ∈ C.coloursAt v := C.mem_coloursAt.mpr ⟨⟨f, hf⟩, hfv, rfl⟩
      have hright : C.colour ⟨f, hf⟩ ∈ D.coloursAt v := D.mem_coloursAt.mpr
        ⟨⟨e, (Finset.mem_union.mp e.property).resolve_left he⟩, hev, hsame⟩
      exact Finset.disjoint_left.mp (hpal v) hleft hright
    · rename_i he hf
      exact @D.proper ⟨e, (Finset.mem_union.mp e.property).resolve_left he⟩
        ⟨f, (Finset.mem_union.mp f.property).resolve_left hf⟩
        (fun h => hne (Subtype.ext (congrArg (fun x : ↥B => (x : E)) h))) hadj hsame

@[simp] theorem ColouringOn.merge_colour_left {A B : Finset E}
    (C : G.ColouringOn A q) (D : G.ColouringOn B q) (hdisj hpal) (e : ↥A) :
    (C.merge D hdisj hpal).colour ⟨e, Finset.mem_union_left _ e.property⟩ = C.colour e := by
  simp [ColouringOn.merge, mergeColours, e.property]

@[simp] theorem ColouringOn.merge_colour_right {A B : Finset E}
    (C : G.ColouringOn A q) (D : G.ColouringOn B q) (hdisj hpal) (e : ↥B) :
    (C.merge D hdisj hpal).colour ⟨e, Finset.mem_union_right _ e.property⟩ = D.colour e := by
  have he : (e : E) ∉ A := fun h => (Finset.disjoint_left.mp hdisj) h e.property
  simp [ColouringOn.merge, mergeColours, he]

theorem ColouringOn.coloursAt_merge {A B : Finset E} (C : G.ColouringOn A q)
    (D : G.ColouringOn B q) (hdisj hpal) (v : V) :
    (C.merge D hdisj hpal).coloursAt v = C.coloursAt v ∪ D.coloursAt v := by
  ext i
  simp only [Finset.mem_union, ColouringOn.mem_coloursAt]
  constructor
  · rintro ⟨e, hinc, he⟩
    by_cases hin : (e : E) ∈ A
    · exact Or.inl ⟨⟨e, hin⟩, hinc, by simpa [ColouringOn.merge, mergeColours, hin] using he⟩
    · exact Or.inr ⟨⟨e, (Finset.mem_union.mp e.property).resolve_left hin⟩, hinc,
        by simpa [ColouringOn.merge, mergeColours, hin] using he⟩
  · rintro (⟨e, hinc, he⟩ | ⟨e, hinc, he⟩)
    · exact ⟨⟨e, Finset.mem_union_left _ e.property⟩, hinc, by simpa using he⟩
    · exact ⟨⟨e, Finset.mem_union_right _ e.property⟩, hinc, by simpa using he⟩

variable [Fintype E]

omit [DecidableEq V] [DecidableEq E] in
theorem ColouringOn.whole (C : G.ColouringOn S q) (hS : S = Finset.univ) : G.EdgeColorable q := by
  subst S
  exact (G.onEdges_univ_colorable_iff q).mp ⟨C.colour, C.proper⟩

/-- In a regular graph the unused palette of a partially coloured vertex has
    exactly the degree of that vertex in the still-uncoloured edge set. -/
theorem ColouringOn.card_unused_eq_remaining_degree (C : G.ColouringOn S q)
    (hreg : G.Regular q) (v : V) :
    (C.coloursAt v)ᶜ.card = (G.onEdges Sᶜ).degree v := by
  rw [C.card_unused, G.onEdges_degree, G.onEdges_degree]
  have hsplit := Finset.card_sdiff_add_card_inter (G.incidentEdges v) S
  have heq : G.incidentEdges v ∩ Sᶜ = G.incidentEdges v \ S := by ext e; simp
  rw [heq]
  have hdeg : (G.incidentEdges v).card = q := hreg v
  omega

/-- Extend a proper exterior colouring by a complementary colouring that uses
    only the missing colours at each vertex. -/
theorem ColouringOn.extend_from_unused (C : G.ColouringOn S q) (D : G.ColouringOn Sᶜ q)
    (huse : ∀ v, D.coloursAt v ⊆ (C.coloursAt v)ᶜ) : G.EdgeColorable q := by
  have hd : Disjoint S Sᶜ := disjoint_compl_right
  have hp (v : V) : Disjoint (C.coloursAt v) (D.coloursAt v) := by
    exact disjoint_compl_right.mono_right (huse v)
  exact (C.merge D hd hp).whole (sup_compl_eq_top : S ∪ Sᶜ = Finset.univ)

end Stiebitz.Multigraph
