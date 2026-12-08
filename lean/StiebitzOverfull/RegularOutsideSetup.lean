import StiebitzOverfull.RegularBoundaryInputs
import StiebitzOverfull.RegularSeedGreedy
import StiebitzOverfull.PaletteLayerCompletion
import StiebitzOverfull.BoundarySize
import StiebitzOverfull.RegularPaletteParameters

/-! The concrete augmented graph and retained blocks for the large-prefix branch. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz

namespace Multigraph

variable {V E W I : Type} {H : Multigraph W I} {G : Multigraph V E}

/-- Retain exactly the image of the copies of an embedding. -/
noncomputable def Embedding.exactImage [Fintype I] (ι : H.Embedding G) :
    H.ExactInclusion G (univ.map ι.edge) where
  vertex := ι.vertex
  edge := Equiv.ofBijective
    (fun e => ⟨ι.edge e, mem_map.mpr ⟨e, mem_univ e, rfl⟩⟩) (by
      constructor
      · intro a b h
        exact ι.edge.injective (congrArg Subtype.val h)
      · rintro ⟨e, he⟩
        obtain ⟨f, _, rfl⟩ := mem_map.mp he
        exact ⟨f, Subtype.ext rfl⟩)
  tail_eq e := ι.tail_eq e
  head_eq e := ι.head_eq e

theorem Embedding.maxMultiplicity_le [Fintype I] [Fintype E]
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (ι : H.Embedding G) :
    H.maxMultiplicity ≤ G.maxMultiplicity := by
  apply (H.maxMultiplicity_le_iff _).mpr
  intro a b
  have hs : (H.edgesBetween a b).map ι.edge ⊆ G.edgesBetween (ι.vertex a) (ι.vertex b) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    rw [G.mem_edgesBetween, HasEndpoints, ι.tail_eq, ι.head_eq]
    obtain h | h := H.mem_edgesBetween.mp hf
    · exact Or.inl ⟨congrArg ι.vertex h.1, congrArg ι.vertex h.2⟩
    · exact Or.inr ⟨congrArg ι.vertex h.1, congrArg ι.vertex h.2⟩
  have hh := card_le_card hs
  rw [card_map] at hh
  exact hh.trans (G.multiplicity_le_maxMultiplicity _ _)

/-- The old copies and vertices are preserved when attaching private leaves. -/
def privateLeafOldEmbedding [Fintype V] [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (q : ℕ) (O : Finset V) : G.Embedding (G.withPrivateLeaves q O) where
  vertex := Function.Embedding.inl
  edge := Function.Embedding.inl
  tail_eq _ := rfl
  head_eq _ := rfl

end Multigraph

namespace OutsideApplication

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} {A : ReserveApplication P R q μ}
variable {F : CriticalPrefix (R.withoutInside A.seed) q} (B : OutsideApplication A F)

abbrev augmented :=
  (flatGraph (F := F)).withPrivateLeaves q A.seedᶜ

noncomputable abbrev augmentedLabels : (V ⊕ (flatGraph (F := F)).PrivateLeaves q A.seedᶜ) →
    Option (Fin B.partition.blocks.card) :=
  Sum.elim B.labels (fun _ => none)

noncomputable abbrev initialEdges :=
  (augmented (F := F)).boundaryCopies B.augmentedLabels

noncomputable def exteriorEmbedding :
    (outsidePrefix R F).Embedding (augmented (F := F)) where
  vertex := (Function.Embedding.subtype _).trans Function.Embedding.inl
  edge := (Function.Embedding.subtype _).trans
    ((Multigraph.flatCopyEquiv (R.insideEdges A.seed)ᶜ F.copies).toEmbedding.trans
      Function.Embedding.inl)
  tail_eq _ := rfl
  head_eq _ := rfl

theorem flat_maxDegree_le (hreg : R.Regular q) : (flatGraph (F := F)).maxDegree ≤ q :=
  (R.onEdges_maxDegree_le _).trans ((R.maxDegree_le_iff _).mpr (fun v => (hreg v).le))

theorem outside_maxMultiplicity_le (hmult : R.maxMultiplicity ≤ μ) :
    (outsidePrefix R F).maxMultiplicity ≤ μ := by
  exact (((R.withoutInside A.seed).onEdges F.copies).induce_maxMultiplicity_le A.seedᶜ).trans
    (((R.withoutInside A.seed).onEdges_maxMultiplicity_le F.copies).trans
      ((R.onEdges_maxMultiplicity_le _).trans hmult))

/-- Every exterior vertex has degree exactly q after adding the private leaves. -/
theorem augmented_degree_exterior (hreg : R.Regular q) (v : ↥A.seedᶜ) :
    (augmented (F := F)).degree (Sum.inl v.val) = q :=
  (flatGraph (F := F)).withPrivateLeaves_degree_old _ (flat_maxDegree_le (F := F) hreg) v.property

/-- The flat prefix has no edge whose endpoints both belong to the reserved seed. -/
theorem flat_edge_exterior (e : ↥(Multigraph.flatCopies (R.insideEdges A.seed)ᶜ F.copies)) :
    (flatGraph (F := F)).tail e ∈ A.seedᶜ ∨ (flatGraph (F := F)).head e ∈ A.seedᶜ := by
  have he := Multigraph.flatCopies_subset ((R.insideEdges A.seed)ᶜ) F.copies e.property
  rw [mem_compl] at he
  change R.tail e.val ∈ A.seedᶜ ∨ R.head e.val ∈ A.seedᶜ
  by_cases ht : R.tail e.val ∈ A.seed
  · exact Or.inr (mem_compl.mpr (fun hh => he (R.mem_insideEdges.mpr ⟨ht, hh⟩)))
  · exact Or.inl (mem_compl.mpr ht)

include F in
theorem prefix_budget_pos (hreg : R.Regular q) : 0 < q := by
  have h : 1 ≤ R.degree (R.tail F.last.val) :=
    Finset.card_pos.mpr ⟨F.last.val, R.mem_incidentEdges.mpr (Or.inl rfl)⟩
  rw [hreg] at h
  omega

/-- Internal ordinary copies, or the retained crossing copies in a bipartite block. -/
noncomputable def internalCopies (i : Fin B.partition.blocks.card) :
    Finset (Multigraph.PrivateLeafCopies (flatGraph (F := F)) q A.seedᶜ) :=
  let S := (B.partition.blockIndex.symm i).val
  let C := B.partition.cellFor S
  let G := outsidePrefix R F
  if CoverCell.flipped C = C then
    (G.insideEdges S).map (exteriorEmbedding (F := F)).edge
  else
    (G.betweenEdges (CoverCell.side C false) (CoverCell.side C true)).map
      (exteriorEmbedding (F := F)).edge

/-- The coloured edge set after the greedy insertion of the same-side copies. -/
noncomputable def completedBoundary : Finset (Multigraph.PrivateLeafCopies (flatGraph (F := F)) q A.seedᶜ) := by
  classical
  exact (univ : Finset (Multigraph.PrivateLeafCopies (flatGraph (F := F)) q A.seedᶜ)) \ univ.biUnion B.internalCopies

end OutsideApplication
end Stiebitz

namespace Stiebitz.OutsideApplication

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} {A : ReserveApplication P R q μ}
variable {F : CriticalPrefix (R.withoutInside A.seed) q} (B : OutsideApplication A F)

/-- Exterior vertices transferred through the old-vertex injection. -/
def augmentedShore (S : Finset ↥A.seedᶜ) : Finset (V ⊕ (flatGraph (F := F)).PrivateLeaves q A.seedᶜ) :=
  Multigraph.oldLift (liftExterior A.seed S) _

theorem mem_augmentedShore_image (S : Finset ↥A.seedᶜ) (v : ↥A.seedᶜ) :
    (exteriorEmbedding (F := F)).vertex v ∈ augmentedShore (F := F) S ↔ v ∈ S := by
  change Sum.inl v.val ∈ Multigraph.oldLift (liftExterior A.seed S) _ ↔ _
  simp only [Multigraph.mem_oldLift_inl, mem_liftExterior_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.property, h⟩⟩

private theorem augmentedShore_old_mem (S : Finset ↥A.seedᶜ) {v : V}
    (hv : Sum.inl v ∈ augmentedShore (F := F) S) : v ∈ A.seedᶜ :=
  (mem_liftExterior_iff.mp (Multigraph.mem_oldLift_inl.mp hv)).choose

private theorem augmentedShore_leaf_notMem (S : Finset ↥A.seedᶜ)
    (w : (flatGraph (F := F)).PrivateLeaves q A.seedᶜ) :
    Sum.inr w ∉ augmentedShore (F := F) S := by
  intro hw
  obtain ⟨v, _, h⟩ := mem_map.mp hw
  exact Sum.inl_ne_inr h

private theorem exterior_edge_of_old {S T : Finset ↥A.seedᶜ}
    (e : Multigraph.PrivateLeafCopies (flatGraph (F := F)) q A.seedᶜ)
    (ht : (augmented (F := F)).tail e ∈ augmentedShore (F := F) S)
    (hh : (augmented (F := F)).head e ∈ augmentedShore (F := F) T) :
    ∃ f, (exteriorEmbedding (F := F)).edge f = e := by
  cases e with
  | inl x =>
    let φ := Multigraph.flatCopyEquiv (R.insideEdges A.seed)ᶜ F.copies
    let y := φ.symm x
    have hy : (φ y).val = x.val := congrArg Subtype.val (φ.apply_symm_apply x)
    have hf : y ∈ ((R.withoutInside A.seed).onEdges F.copies).insideEdges A.seedᶜ := by
      apply ((R.withoutInside A.seed).onEdges F.copies).mem_insideEdges.mpr
      change R.tail y.val.val ∈ A.seedᶜ ∧ R.head y.val.val ∈ A.seedᶜ
      change y.val.val = x.val at hy
      rw [hy]
      exact ⟨augmentedShore_old_mem S ht, augmentedShore_old_mem T hh⟩
    refine ⟨⟨y, hf⟩, ?_⟩
    change Sum.inl (φ y) = Sum.inl x
    rw [φ.apply_symm_apply x]
  | inr a =>
    cases a with
    | inl z => exact z.elim
    | inr z => exact (augmentedShore_leaf_notMem T z.2.1 hh).elim

theorem exterior_inside_eq (S : Finset ↥A.seedᶜ) :
    ((outsidePrefix R F).insideEdges S).map (exteriorEmbedding (F := F)).edge =
      (augmented (F := F)).insideEdges (augmentedShore (F := F) S) := by
  let ι := exteriorEmbedding (F := F)
  ext e
  rw [mem_map, Multigraph.mem_insideEdges]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have h := (outsidePrefix R F).mem_insideEdges.mp hf
    rw [ι.tail_eq, ι.head_eq]
    exact ⟨(mem_augmentedShore_image S _).mpr h.1, (mem_augmentedShore_image S _).mpr h.2⟩
  · rintro ⟨ht, hh⟩
    obtain ⟨f, rfl⟩ := exterior_edge_of_old e ht hh
    rw [ι.tail_eq] at ht
    rw [ι.head_eq] at hh
    exact ⟨f, (outsidePrefix R F).mem_insideEdges.mpr
      ⟨(mem_augmentedShore_image S _).mp ht, (mem_augmentedShore_image S _).mp hh⟩, rfl⟩

theorem exterior_between_eq (S T : Finset ↥A.seedᶜ) :
    ((outsidePrefix R F).betweenEdges S T).map (exteriorEmbedding (F := F)).edge =
      (augmented (F := F)).betweenEdges (augmentedShore (F := F) S)
        (augmentedShore (F := F) T) := by
  let ι := exteriorEmbedding (F := F)
  ext e
  rw [mem_map, Multigraph.mem_betweenEdges]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [ι.tail_eq, ι.head_eq]
    rcases (outsidePrefix R F).mem_betweenEdges.mp hf with h | h
    · exact Or.inl ⟨(mem_augmentedShore_image S _).mpr h.1, (mem_augmentedShore_image T _).mpr h.2⟩
    · exact Or.inr ⟨(mem_augmentedShore_image T _).mpr h.1, (mem_augmentedShore_image S _).mpr h.2⟩
  · rintro (⟨ht, hh⟩ | ⟨ht, hh⟩)
    · obtain ⟨f, rfl⟩ := exterior_edge_of_old e ht hh
      rw [ι.tail_eq] at ht
      rw [ι.head_eq] at hh
      exact ⟨f, (outsidePrefix R F).mem_betweenEdges.mpr
        (Or.inl ⟨(mem_augmentedShore_image S _).mp ht, (mem_augmentedShore_image T _).mp hh⟩), rfl⟩
    · obtain ⟨f, rfl⟩ := exterior_edge_of_old e ht hh
      rw [ι.tail_eq] at ht
      rw [ι.head_eq] at hh
      exact ⟨f, (outsidePrefix R F).mem_betweenEdges.mpr
        (Or.inr ⟨(mem_augmentedShore_image T _).mp ht, (mem_augmentedShore_image S _).mp hh⟩), rfl⟩

noncomputable abbrev shore (i : Fin B.partition.blocks.card) : Finset ↥A.seedᶜ :=
  (B.partition.blockIndex.symm i).val

noncomputable abbrev cell (i : Fin B.partition.blocks.card) :=
  B.partition.cellFor (B.shore i)

noncomputable abbrev blockShore (i : Fin B.partition.blocks.card) :=
  augmentedShore (F := F) (B.shore i)

noncomputable abbrev sideShore (i : Fin B.partition.blocks.card) (tag : Bool) :=
  augmentedShore (F := F) (CoverCell.side (B.cell i) tag)

theorem blockShore_eq (i : Fin B.partition.blocks.card) :
    B.blockShore i = labelledBlock B.augmentedLabels i := by
  rw [show B.blockShore i = Multigraph.oldLift (liftExterior A.seed (B.shore i)) _ from rfl,
    ← B.labelledBlock_eq_lift]
  ext x
  cases x with
  | inl v =>
    simp [Multigraph.mem_oldLift_inl, labelledBlock, augmentedLabels]
  | inr w =>
    simp [Multigraph.oldLift, labelledBlock, augmentedLabels,
      Function.Embedding.inl, mem_map]

theorem sideShore_union (i : Fin B.partition.blocks.card) :
    B.sideShore i false ∪ B.sideShore i true = B.blockShore i := by
  have h := B.partition.projection (B.shore i) (B.partition.blockIndex.symm i).property
  change augmentedShore (F := F) (CoverCell.side (B.cell i) false) ∪
    augmentedShore (F := F) (CoverCell.side (B.cell i) true) = augmentedShore (F := F) (B.shore i)
  simp only [augmentedShore, liftExterior, Multigraph.oldLift, ← map_union]
  rw [← CoverCell.project_eq_union_sides, h]

theorem internalCopies_eq (i : Fin B.partition.blocks.card) :
    B.internalCopies i = if CoverCell.flipped (B.cell i) = B.cell i then
      (augmented (F := F)).insideEdges (B.blockShore i)
    else
      (augmented (F := F)).betweenEdges (B.sideShore i false) (B.sideShore i true) := by
  unfold internalCopies
  simp only [exterior_inside_eq, exterior_between_eq]

end Stiebitz.OutsideApplication
