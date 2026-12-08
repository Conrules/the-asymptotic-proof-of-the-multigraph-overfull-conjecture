import StiebitzOverfull.BoundaryInitialColour

namespace Stiebitz.Multigraph

open Finset

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Multigraph V E)

abbrev PrivateLeafCopies (q : ℕ) (O : Finset V) := CompletionEdge E Empty (G.privateLeafSlot q O)

private def registerLeaf (q : ℕ) (O : Finset V) (w : G.PrivateLeaves q O) :
    CrossSlot (G.privateLeafSlot q O) :=
  ⟨w.1, w, ⟨0, by simp [privateLeafSlot]⟩⟩

omit [Fintype V] in
private theorem leaf_attachment_eq {q : ℕ} {O : Finset V} (a : CrossSlot (G.privateLeafSlot q O)) :
    a.2.1.1 = a.1 := by
  by_contra h
  have hi := a.2.2.isLt
  simp [privateLeafSlot, h] at hi

omit [Fintype V] in
private theorem registerLeaf_eq {q : ℕ} {O : Finset V} (a : CrossSlot (G.privateLeafSlot q O)) :
    G.registerLeaf q O a.2.1 = a := by
  obtain ⟨v, w, i⟩ := a
  have he : w.1 = v := G.leaf_attachment_eq ⟨v, w, i⟩
  subst v
  have hlt : i.val < 1 := by simpa [privateLeafSlot] using i.isLt
  have hi : (⟨0, by simp [privateLeafSlot]⟩ : Fin (G.privateLeafSlot q O w.1 w)) = i :=
    Fin.ext (by change 0 = i.val; omega)
  simp [registerLeaf, hi]

/-- Retain every private leaf edge, and precisely the specified old edge copies. -/
noncomputable def privateLeavesRetained (q : ℕ) (O : Finset V) (s : Finset E) : Finset (G.PrivateLeafCopies q O) := by
  classical exact univ.filter (fun e => e.elim (fun a => a ∈ s) (fun _ => True))

@[simp] theorem mem_privateLeavesRetained_old (q : ℕ) (O : Finset V) (s : Finset E) (e : E) :
    (Sum.inl e : G.PrivateLeafCopies q O) ∈ G.privateLeavesRetained q O s ↔ e ∈ s := by
  simp [privateLeavesRetained]

private def leafProject {q : ℕ} {O : Finset V} {s : Finset E} :
    ↥(G.privateLeavesRetained q O s) → (↥s ⊕ G.PrivateLeaves q O)
  | ⟨.inl e, he⟩ => .inl ⟨e, (G.mem_privateLeavesRetained_old q O s e).mp he⟩
  | ⟨.inr (.inl e), _⟩ => nomatch e
  | ⟨.inr (.inr a), _⟩ => .inr a.2.1

private def leafLift {q : ℕ} {O : Finset V} {s : Finset E} :
    (↥s ⊕ G.PrivateLeaves q O) → ↥(G.privateLeavesRetained q O s)
  | .inl e => ⟨.inl e, (G.mem_privateLeavesRetained_old q O s e).mpr e.property⟩
  | .inr w => ⟨.inr (.inr (G.registerLeaf q O w)), by simp [privateLeavesRetained]⟩

/-- The leaf-edge representation that has one edge per leaf is equivalent
to the generic multigraph assembled from old and new slots. -/
def privateLeafEdgeEquiv (q : ℕ) (O : Finset V) (s : Finset E) :
    ↥(G.privateLeavesRetained q O s) ≃ (↥s ⊕ G.PrivateLeaves q O) where
  toFun := G.leafProject
  invFun := G.leafLift
  left_inv a := by
    rcases a with ⟨e | ⟨e | a⟩, h⟩
    · rfl
    · exact e.elim
    · apply Subtype.ext
      change Sum.inr (Sum.inr (G.registerLeaf q O a.2.1)) = Sum.inr (Sum.inr a)
      rw [G.registerLeaf_eq a]
  right_inv a := by cases a <;> rfl

def privateLeafOnEmbedding (q : ℕ) (O : Finset V) (s : Finset E) :
    ((G.withPrivateLeaves q O).onEdges (G.privateLeavesRetained q O s)).Embedding (G.withPrivateLeavesOn q O s) where
  vertex := Function.Embedding.refl _
  edge := (G.privateLeafEdgeEquiv q O s).toEmbedding
  tail_eq e := by
    rcases e with ⟨e | ⟨e | a⟩, h⟩
    · rfl
    · exact e.elim
    · exact congrArg Sum.inl (G.leaf_attachment_eq a)
  head_eq e := by
    rcases e with ⟨e | ⟨e | a⟩, h⟩
    · rfl
    · exact e.elim
    · rfl

/-- Extend a partial old colouring to the actual leaf-augmented graph
while retaining the assignment on every old edge copy. -/
theorem ColouringOn.exists_extend_privateLeafSlots [DecidableEq E] {q : ℕ} {s : Finset E} (C : G.ColouringOn s q)
    (O : Finset V) :
    ∃ D : (G.withPrivateLeaves q O).ColouringOn (G.privateLeavesRetained q O s) q,
      ∀ e : ↥s, D.colour (G.leafLift (.inl e)) = C.colour e := by
  obtain ⟨c, hc, hkeep⟩ := C.exists_extend_privateLeaves G O
  let f := G.privateLeafOnEmbedding q O s
  exact ⟨⟨c ∘ f.edge, f.properColoring hc⟩, hkeep⟩

/-- When the missing old copy is internal to a single block, the initial
boundary colouring can be obtained just by restriction. -/
theorem colourable_boundary_of_deleted_internal [DecidableEq E] {q : ℕ} (O : Finset V) {e : E}
    (C : G.ColouringOn (univ.erase e) q) (labels : (V ⊕ G.PrivateLeaves q O) → Option L)
    (hi : ∃ i, labels (.inl (G.tail e)) = some i ∧ labels (.inl (G.head e)) = some i) :
    ((G.withPrivateLeaves q O).boundaryGraph labels).EdgeColorable q := by
  classical
  let R := G.withPrivateLeaves q O
  obtain ⟨D, _⟩ := C.exists_extend_privateLeafSlots G O
  have hs : R.boundaryCopies labels ⊆ G.privateLeavesRetained q O (univ.erase e) := by
    intro a ha
    cases a with
    | inr a => simp [privateLeavesRetained]
    | inl a =>
      rw [G.mem_privateLeavesRetained_old, mem_erase]
      refine ⟨?_, mem_univ _⟩
      intro he
      subst a
      have h := (mem_filter.mp ha).2
      exact h hi
  exact R.onEdges_colorable_of_subset hs ⟨D.colour, D.proper⟩

end Stiebitz.Multigraph
