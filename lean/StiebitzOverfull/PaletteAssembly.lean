import StiebitzOverfull.Palette

/-! Assembly of a boundary colouring and the independent internal block colourings. -/

open scoped Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [DecidableEq V] (G : Multigraph V E) {q : ℕ}

omit [DecidableEq V] in
private theorem colour_transport {I : Type} {parts : I → Finset E}
    (colours : ∀ i, G.ColouringOn (parts i) q) {i j : I} (hij : i = j)
    (e : E) (he : e ∈ parts j) :
    (colours j).colour ⟨e, he⟩ = (colours i).colour ⟨e, hij.symm ▸ he⟩ := by
  subst j
  rfl

/-- Select a local colouring for every edge, then use the disjoint palettes to
    compare incident edges selected in different parts. -/
theorem ColouringOn.exists_of_family {I : Type} (S : Finset E) (parts : I → Finset E)
    (colours : ∀ i, G.ColouringOn (parts i) q)
    (cover : ∀ e ∈ S, ∃ i, e ∈ parts i)
    (different : ∀ i j, i ≠ j → ∀ v, Disjoint ((colours i).coloursAt v) ((colours j).coloursAt v)) :
    Nonempty (G.ColouringOn S q) := by
  let index (e : ↥S) : I := (cover e e.property).choose
  let entry (e : ↥S) : ↥(parts (index e)) := ⟨e, (cover e e.property).choose_spec⟩
  refine ⟨⟨fun e => (colours (index e)).colour (entry e), ?_⟩⟩
  intro e f hne hadj heq
  by_cases hi : index e = index f
  · have hcol := (colours (index e)).proper (e := entry e)
      (f := ⟨f, hi.symm ▸ (entry f).property⟩)
    refine hcol (fun h => hne (Subtype.ext (congrArg (fun x : ↥(parts (index e)) => (x : E)) h)))
      hadj ?_
    exact heq.trans (colour_transport G colours hi f (entry f).property)
  · obtain ⟨v, he, hf⟩ := hadj
    have hleft := (colours (index e)).mem_coloursAt.mpr ⟨entry e, he, rfl⟩
    have hright := (colours (index f)).mem_coloursAt.mpr ⟨entry f, hf, heq.symm⟩
    exact Finset.disjoint_left.mp (different (index e) (index f) hi v) hleft hright

variable [Fintype E]

/-- Boundary edges are already coloured. Each interior part comes with a prescribed
    palette at each vertex. The last fields express compatibility on the original graph. -/
structure PalettePlan (q : ℕ) where
  boundary : Finset E
  boundaryColouring : G.ColouringOn boundary q
  count : ℕ
  internal : Fin count → Finset E
  required : Fin count → V → Finset (Fin q)
  cover : ∀ e : E, e ∈ boundary ∨ ∃ j, e ∈ internal j
  disjoint_boundary : ∀ i v, Disjoint (boundaryColouring.coloursAt v) (required i v)
  disjoint_internal : ∀ i j, i ≠ j → ∀ v, Disjoint (required i v) (required j v)

/-- The exact remaining local obligation supplied by a prescribed-palette theorem. -/
def PalettePlan.Solvable (P : G.PalettePlan q) : Prop :=
  ∀ i, ∃ C : G.ColouringOn (P.internal i) q, ∀ v, C.coloursAt v = P.required i v

/-- A boundary plan whose prescribed palettes can all be realised colours the graph. -/
theorem PalettePlan.edgeColorable (P : G.PalettePlan q) (hp : P.Solvable G) :
    G.EdgeColorable q := by
  classical
  choose localColour exactPalette using hp
  let parts : Option (Fin P.count) → Finset E := fun i => i.elim P.boundary P.internal
  let colours (i : Option (Fin P.count)) : G.ColouringOn (parts i) q :=
    match i with
    | none => P.boundaryColouring
    | some j => localColour j
  have hcover : ∀ e ∈ (Finset.univ : Finset E), ∃ i, e ∈ parts i := by
    intro e _
    rcases P.cover e with he | ⟨j, he⟩
    · exact ⟨none, he⟩
    · exact ⟨some j, he⟩
  have hdisj (i j : Option (Fin P.count)) (hne : i ≠ j) (v : V) :
      Disjoint ((colours i).coloursAt v) ((colours j).coloursAt v) := by
    cases i <;> cases j
    · exact (hne rfl).elim
    · rename_i j
      change Disjoint (P.boundaryColouring.coloursAt v) ((localColour j).coloursAt v)
      rw [exactPalette]
      exact P.disjoint_boundary j v
    · rename_i i
      change Disjoint ((localColour i).coloursAt v) (P.boundaryColouring.coloursAt v)
      rw [exactPalette]
      exact (P.disjoint_boundary i v).symm
    · rename_i i j
      change Disjoint ((localColour i).coloursAt v) ((localColour j).coloursAt v)
      rw [exactPalette, exactPalette]
      exact P.disjoint_internal i j (fun h => hne (congrArg some h)) v
  obtain ⟨C⟩ := ColouringOn.exists_of_family G Finset.univ parts colours hcover hdisj
  exact C.whole rfl

end Stiebitz.Multigraph
