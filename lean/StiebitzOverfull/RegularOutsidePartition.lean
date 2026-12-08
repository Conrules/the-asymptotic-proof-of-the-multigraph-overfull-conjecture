import StiebitzOverfull.RegularOutsideParity

/-! The signed and unsigned partition for balancing the actual augmented prefix. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.OutsideApplication

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} {A : ReserveApplication P R q μ}
variable {F : CriticalPrefix (R.withoutInside A.seed) q} (B : OutsideApplication A F)

local notation "J" => augmented (F := F)
local notation "X" => flatGraph (F := F)
local notation "G" => outsidePrefix R F

abbrev OldExterior : Finset (V ⊕ (X).PrivateLeaves q A.seedᶜ) :=
  Multigraph.oldLift A.seedᶜ _

noncomputable abbrev ordinaryIndices : Finset (Fin B.partition.blocks.card) :=
  univ.filter fun i => CoverCell.flipped (B.cell i) = B.cell i

noncomputable abbrev signedIndices : Finset (Fin B.partition.blocks.card) :=
  univ.filter fun i => CoverCell.flipped (B.cell i) ≠ B.cell i

noncomputable def signedIndex : ↥B.signedIndices ≃ Fin B.signedIndices.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

noncomputable def ordinaryIndex : ↥B.ordinaryIndices ≃ Fin B.ordinaryIndices.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

noncomputable def balancingPart (v : V ⊕ (X).PrivateLeaves q A.seedᶜ) :
    Option ((Fin B.signedIndices.card × Bool) ⊕ Fin (B.ordinaryIndices.card + 1)) :=
  match B.augmentedLabels v with
  | none => if v ∈ OldExterior (F := F) then none else some (.inr (Fin.last _))
  | some i =>
    if h : CoverCell.flipped (B.cell i) = B.cell i then
      some (.inr ((B.ordinaryIndex ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩).castSucc))
    else
      some (.inl (B.signedIndex ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩,
        decide (v ∈ B.sideShore i true)))

theorem sideShore_subset (i : Fin B.partition.blocks.card) (t : Bool) :
    B.sideShore i t ⊆ B.blockShore i := by
  rw [← B.sideShore_union i]
  cases t <;> simp

theorem sideShore_disjoint {i : Fin B.partition.blocks.card}
    (hfix : CoverCell.flipped (B.cell i) ≠ B.cell i) :
    Disjoint (B.sideShore i false) (B.sideShore i true) := by
  apply disjoint_left.mpr
  intro v hf ht
  obtain ⟨u, hu, rfl⟩ := exists_exteriorVertex hf
  exact disjoint_left.mp (B.partition.bipartite_disjoint _ (B.partition.blockIndex.symm i).property hfix)
    hu ((mem_augmentedShore_image _ u).mp ht)

theorem blockShore_subset_exterior (i : Fin B.partition.blocks.card) :
    B.blockShore i ⊆ OldExterior (F := F) := by
  intro v hv
  obtain ⟨u, _, rfl⟩ := exists_exteriorVertex hv
  exact Multigraph.mem_oldLift_inl.mpr u.property

private theorem tag_test (i : Fin B.partition.blocks.card) (hfix : CoverCell.flipped (B.cell i) ≠ B.cell i)
    {v : V ⊕ (X).PrivateLeaves q A.seedᶜ} (hv : v ∈ B.blockShore i) (tag : Bool) :
    decide (v ∈ B.sideShore i true) = tag ↔ v ∈ B.sideShore i tag := by
  cases tag
  · have hdis := B.sideShore_disjoint hfix
    rw [decide_eq_false_iff_not]
    exact ⟨fun h => (mem_union.mp (B.sideShore_union i ▸ hv)).resolve_right h,
      fun h hh => disjoint_left.mp hdis h hh⟩
  · exact decide_eq_true_iff

theorem balancing_signedSide (j : Fin B.signedIndices.card) (tag : Bool) :
    BalancePartition.signedSide B.balancingPart j tag = B.sideShore (B.signedIndex.symm j).val tag := by
  let i := B.signedIndex.symm j
  have hfix := (mem_filter.mp i.property).2
  ext v
  rw [BalancePartition.signedSide, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · intro h
    unfold balancingPart at h
    split at h
    · split at h <;> cases h
    · rename_i k hk
      split at h
      · cases h
      · rename_i hn
        obtain ⟨hp, ht⟩ := Prod.mk.inj (Sum.inl.inj (Option.some.inj h))
        have he : k = i.val := congrArg Subtype.val
          (B.signedIndex.injective (hp.trans (B.signedIndex.apply_symm_apply j).symm))
        subst k
        exact (B.tag_test i.val hfix (B.blockShore_eq i.val ▸ mem_filter.mpr ⟨mem_univ _, hk⟩) tag).mp ht
  · intro hv
    have hb := B.sideShore_subset i.val tag hv
    rw [B.blockShore_eq] at hb
    have hl := (mem_filter.mp hb).2
    have ht := (B.tag_test i.val hfix (B.blockShore_eq i.val ▸ hb) tag).mpr hv
    simp only [balancingPart, hl, dif_neg hfix, ht]
    exact congrArg (fun x => some (Sum.inl (x, tag))) (B.signedIndex.apply_symm_apply j)

theorem balancing_signedBlock (j : Fin B.signedIndices.card) :
    BalancePartition.signedBlock B.balancingPart j = B.blockShore (B.signedIndex.symm j).val := by
  rw [← B.sideShore_union (B.signedIndex.symm j).val, ← B.balancing_signedSide j false,
    ← B.balancing_signedSide j true]
  ext v
  simp only [BalancePartition.signedBlock, BalancePartition.signedSide,
    mem_union, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => by cases s; exact Or.inl hs; exact Or.inr hs,
    fun h => h.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)⟩

theorem balancing_ordinaryBlock (j : Fin B.ordinaryIndices.card) :
    BalancePartition.plainBlock B.balancingPart j.castSucc = B.blockShore (B.ordinaryIndex.symm j).val := by
  let i := B.ordinaryIndex.symm j
  have hfix := (mem_filter.mp i.property).2
  ext v
  rw [BalancePartition.plainBlock, mem_filter, B.blockShore_eq, labelledBlock, mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · intro h
    unfold balancingPart at h
    split at h
    · split at h
      · cases h
      · have he := Sum.inr.inj (Option.some.inj h)
        exact (Fin.ne_of_lt (Fin.castSucc_lt_last j) he.symm).elim
    · rename_i k hk
      split at h
      · have hp := Fin.castSucc_injective _ (Sum.inr.inj (Option.some.inj h))
        have he : k = i.val := congrArg Subtype.val
          (B.ordinaryIndex.injective (hp.trans (B.ordinaryIndex.apply_symm_apply j).symm))
        simpa only [he] using hk
      · cases h
  · intro hv
    change B.augmentedLabels v = some i.val at hv
    simp only [balancingPart, hv, dif_pos hfix]
    exact congrArg (fun x : Fin B.ordinaryIndices.card => some (Sum.inr x.castSucc))
      (B.ordinaryIndex.apply_symm_apply j)

theorem balancing_extraBlock :
    BalancePartition.plainBlock B.balancingPart (Fin.last _) = (OldExterior (F := F))ᶜ := by
  ext v
  simp only [BalancePartition.plainBlock, mem_filter, mem_univ, true_and, mem_compl]
  cases hl : B.augmentedLabels v with
  | none => simp [balancingPart, hl]
  | some i =>
    have hv : v ∈ OldExterior (F := F) :=
      B.blockShore_subset_exterior i (B.blockShore_eq i ▸ mem_filter.mpr ⟨mem_univ _, hl⟩)
    have hn : B.balancingPart v ≠ some (.inr (Fin.last _)) := by
      by_cases hfix : CoverCell.flipped (B.cell i) = B.cell i
      · simp only [balancingPart, hl, dif_pos hfix]
        intro h
        exact (Fin.ne_of_lt (Fin.castSucc_lt_last _) (Sum.inr.inj (Option.some.inj h))).elim
      · simp [balancingPart, hl, hfix]
    simp [hn, hv]

theorem balancing_saturation (hreg : R.Regular q) (C : (J).ColouringOn B.completedBoundary q)
    (v : V ⊕ (X).PrivateLeaves q A.seedᶜ) (hv : B.balancingPart v = none) (a : Fin q) :
    a ∈ C.coloursAt v := by
  cases hl : B.augmentedLabels v with
  | none =>
    have hvO : v ∈ OldExterior (F := F) := by simpa [balancingPart, hl] using hv
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hvO
    have hu' : (⟨u, hu⟩ : ↥A.seedᶜ) ∈ B.partition.exceptional := by
      apply (B.partition.indexOf_eq_none_iff _).mp
      change B.labels u = none at hl
      simpa only [labels, dif_pos hu] using hl
    exact C.coverage_of_full_degree (B.completedBoundary_degree_exceptional hreg ⟨u, hu⟩ hu') a
  | some i =>
    by_cases hfix : CoverCell.flipped (B.cell i) = B.cell i <;>
      simp [balancingPart, hl, hfix] at hv

/-- The number of signed sides and unsigned blocks, counting the single
additional unsigned block, is at most five. -/
theorem balancing_parts_le : 2 * B.signedIndices.card + (B.ordinaryIndices.card + 1) ≤ 5 := by
  have hsum : ∑ i : Fin B.partition.blocks.card, CoverCell.sideCount (B.cell i) ≤ 4 := by
    have h := B.partition.side_count
    have hfloor : ⌊(41 / 10 : ℝ)⌋₊ = 4 := by
      apply (Nat.floor_eq_iff' (by decide)).mpr
      norm_num
    calc
      _ = ∑ s : ↥B.partition.blocks, CoverCell.sideCount (B.partition.cellFor s.val) :=
        Equiv.sum_comp B.partition.blockIndex.symm (fun s : ↥B.partition.blocks =>
          CoverCell.sideCount (B.partition.cellFor s.val))
      _ = ∑ s ∈ B.partition.blocks, CoverCell.sideCount (B.partition.cellFor s) :=
        B.partition.blocks.sum_coe_sort (fun s => CoverCell.sideCount (B.partition.cellFor s))
      _ ≤ _ := h.trans_eq hfloor
  have he :
      ∑ i : Fin B.partition.blocks.card, CoverCell.sideCount (B.cell i) =
      B.ordinaryIndices.card + 2 * B.signedIndices.card := by
    simp only [CoverCell.sideCount]
    rw [show (fun i : Fin B.partition.blocks.card =>
        if CoverCell.flipped (B.cell i) = B.cell i then (1 : ℕ) else 2) =
      fun i => (if CoverCell.flipped (B.cell i) = B.cell i then 1 else 0) +
        (if CoverCell.flipped (B.cell i) ≠ B.cell i then 2 else 0) by
      funext i; by_cases h : CoverCell.flipped (B.cell i) = B.cell i <;> simp [h]]
    have hcount (p : Fin B.partition.blocks.card → Prop) [DecidablePred p] (n : ℕ) :
        (∑ i, if p i then n else 0) = n * (univ.filter p).card := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.mul_comm]
      rfl
    rw [sum_add_distrib, hcount, hcount, one_mul]
  omega

end Stiebitz.OutsideApplication
