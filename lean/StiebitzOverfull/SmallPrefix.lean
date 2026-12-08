import StiebitzOverfull.BoundaryContracts
import StiebitzOverfull.RegularProof
import StiebitzOverfull.Relabel

/-! Applying the ambient boundary theorem when the outside is all exceptional. -/

open Finset

namespace Stiebitz.Multigraph

variable {V E : Type} (G : Multigraph V E)

/-- The image of a second restriction inside the original edge-copy type. -/
def flatCopies (A : Finset E) (B : Finset ↥A) : Finset E :=
  B.map (Function.Embedding.subtype (fun e => e ∈ A))

theorem flatCopies_subset (A : Finset E) (B : Finset ↥A) : flatCopies A B ⊆ A := by
  intro e he
  obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
  exact f.property

noncomputable def flatCopyEquiv (A : Finset E) (B : Finset ↥A) : ↥B ≃ ↥(flatCopies A B) :=
  Equiv.ofBijective (fun e => ⟨e.val.val, Finset.mem_map.mpr ⟨e, e.property, rfl⟩⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥(flatCopies A B) => x.val) h))
    · intro e
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp e.property
      exact ⟨⟨a, ha⟩, Subtype.ext he⟩)

private theorem multigraph_eq_of_ends {T J : Multigraph V F}
    (ht : T.tail = J.tail) (hh : T.head = J.head) : T = J := by
  cases T
  cases J
  cases ht
  cases hh
  rfl

/-- Flattening preserves the actual edge copies and both endpoints. -/
theorem flatGraph_eq_relabel (A : Finset E) (B : Finset ↥A) :
    G.onEdges (flatCopies A B) = ((G.onEdges A).onEdges B).relabel (Equiv.refl V) (flatCopyEquiv A B) := by
  apply multigraph_eq_of_ends <;> funext e
  · have h := congrArg (fun x : ↥(flatCopies A B) => x.val) ((flatCopyEquiv A B).apply_symm_apply e)
    exact (congrArg G.tail h).symm
  · have h := congrArg (fun x : ↥(flatCopies A B) => x.val) ((flatCopyEquiv A B).apply_symm_apply e)
    exact (congrArg G.head h).symm

noncomputable def flatGraphEmbedding (A : Finset E) (B : Finset ↥A) :
    ((G.onEdges A).onEdges B).Embedding (G.onEdges (flatCopies A B)) where
  vertex := Function.Embedding.refl V
  edge := (flatCopyEquiv A B).toEmbedding
  tail_eq _ := rfl
  head_eq _ := rfl

section EdgeDeletion

variable [DecidableEq E] {A : Finset E} {B : Finset ↥A}

/-- Removing a selected copy from the flat subgraph is a relabelled restriction
    of the nested prefix with that copy erased. -/
noncomputable def flatEraseEmbedding (e : ↥B) :
    ((G.onEdges (flatCopies A B)).onEdges (univ.erase (flatCopyEquiv A B e))).Embedding
      ((G.onEdges A).onEdges (B.erase e.val)) where
  vertex := Function.Embedding.refl V
  edge := {
    toFun f := by
      let g := (flatCopyEquiv A B).symm f.val
      have hne : g ≠ e := fun h => (Finset.mem_erase.mp f.property).1
        (((flatCopyEquiv A B).apply_symm_apply f.val).symm.trans (congrArg (flatCopyEquiv A B) h))
      exact ⟨g.val, Finset.mem_erase.mpr ⟨fun hh => hne (Subtype.ext hh), g.property⟩⟩
    inj' f f' h := by
      apply Subtype.ext
      apply (flatCopyEquiv A B).symm.injective
      exact Subtype.ext (congrArg (fun y : ↥(B.erase e.val) => y.val) h)
  }
  tail_eq f := by
    have h := congrArg Subtype.val ((flatCopyEquiv A B).apply_symm_apply f.val)
    exact congrArg G.tail h
  head_eq f := by
    have h := congrArg Subtype.val ((flatCopyEquiv A B).apply_symm_apply f.val)
    exact congrArg G.head h

end EdgeDeletion

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- When there are no labelled blocks, every old edge is an edge of the
    leaf-augmented boundary. -/
noncomputable def allExceptionalEmbedding (q : ℕ) (O : Finset V) :
    G.Embedding (G.privateLeafBoundary q O (fun _ => (none : Option (Fin 0)))) where
  vertex := Function.Embedding.inl
  edge := {
    toFun e := ⟨Sum.inl e, by
      classical
      simp only [boundaryCopies, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨i, _⟩
      exact Fin.elim0 i⟩
    inj' e f h := Sum.inl.inj (congrArg Subtype.val h)
  }
  tail_eq _ := rfl
  head_eq _ := rfl

end Stiebitz.Multigraph

namespace Stiebitz

open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The small-outside branch, given the explicit ambient boundary theorem.
    The input to that theorem is the flat version of the first failing prefix,
    with its erased-edge colouring and its induced odd capacity preserved. -/
theorem smallPrefix_colourable_of_ambient (ambient : BoundaryAmbientTheorem)
    (R : Multigraph V E) (q μ : ℕ) (S : Finset V)
    (F : CriticalPrefix (R.withoutInside S) q)
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (heven : Even R.order) (hreg : R.Regular q) (hmult : R.maxMultiplicity ≤ μ)
    (horder : (R.order : ℚ) ≤ 5 * ((q : ℚ) / μ) + 19 / 4)
    (hseed : ((q : ℚ) / μ) / 2 ≤ (S.card : ℚ)) (hcap : R.OddCapacity q)
    (hsmall : (Sᶜ.card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ))
    (hout : ∀ v ∈ S, (((R.withoutInside S).onEdges F.copies).degree v : ℚ) ≤ boundaryTolerance * q) :
    ((R.withoutInside S).onEdges F.copies).EdgeColorable q := by
  let A := (R.insideEdges S)ᶜ
  let B := Multigraph.flatCopies A F.copies
  let X := R.onEdges B
  let labels : V → Option (Fin 0) := fun _ => none
  have hB : Disjoint B (R.insideEdges S) :=
    disjoint_compl_left.mono_left (Multigraph.flatCopies_subset A F.copies)
  let e : ↥F.copies := ⟨F.last, F.last_mem⟩
  have herase : ∃ f : ↥B, (X.onEdges (univ.erase f)).EdgeColorable q :=
    ⟨Multigraph.flatCopyEquiv A F.copies e, (R.flatEraseEmbedding e).edgeColorable F.without_last⟩
  have hdeg (v : V) (hv : v ∈ S) : (X.degree v : ℚ) ≤ boundaryTolerance * q := by
    have hEq : X.degree v = ((R.withoutInside S).onEdges F.copies).degree v := by
      unfold X B
      rw [Multigraph.flatGraph_eq_relabel]
      exact ((R.onEdges A).onEdges F.copies).relabel_degree (Equiv.refl V)
        (Multigraph.flatCopyEquiv A F.copies) v
    rw [hEq]
    exact hout v hv
  have hU : (exceptionalVertices Sᶜ labels).card = Sᶜ.card := by simp [exceptionalVertices, labels]
  have hf := ambient V E R q μ S B 0 labels hμ hD heven hreg hmult horder hseed hB
    (R.onEdges_oddCapacity B hcap) herase (fun v hv => ⟨hdeg v hv, rfl⟩) (by decide)
    (hU.symm ▸ hsmall) (fun i => Fin.elim0 i)
  obtain ⟨C, _, _⟩ := hf
  have hcolour := (X.allExceptionalEmbedding q Sᶜ).edgeColorable (C.whole rfl)
  exact (R.flatGraphEmbedding A F.copies).edgeColorable hcolour

end Stiebitz
