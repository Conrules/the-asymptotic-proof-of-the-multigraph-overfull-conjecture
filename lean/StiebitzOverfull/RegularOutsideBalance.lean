import StiebitzOverfull.RegularOutsidePartition
import Mathlib.Algebra.BigOperators.ModEq

/-! Balancing the actual exterior partitions and obtaining the palette bounds. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.OutsideApplication

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℕ → ℕ}
variable {N : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η N} {A : ReserveApplication P R q μ}
variable {F : CriticalPrefix (R.withoutInside A.seed) q} (B : OutsideApplication A F)

local notation "J" => augmented (F := F)
local notation "X" => flatGraph (F := F)
noncomputable local instance outsideDecidableEqBalance : DecidableEq ((X).PrivateLeafCopies q A.seedᶜ) := Classical.decEq _

noncomputable abbrev exceptionalShore := augmentedShore (F := F) B.partition.exceptional

theorem exterior_decomposition :
    OldExterior (F := F) = (univ.biUnion B.blockShore) ∪ B.exceptionalShore := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
    let u' : ↥A.seedᶜ := ⟨u, hu⟩
    by_cases hE : u' ∈ B.partition.exceptional
    · exact mem_union_right _ ((mem_augmentedShore_image _ u').mpr hE)
    · obtain ⟨S, hS, huS⟩ := (B.partition.partition u').mp hE
      let i := B.partition.blockIndex ⟨S, hS⟩
      have hi : B.shore i = S := by
        unfold shore i
        rw [Equiv.symm_apply_apply]
      exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, (mem_augmentedShore_image _ u').mpr (hi ▸ huS)⟩)
  · rintro h
    rcases mem_union.mp h with h | h
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact B.blockShore_subset_exterior i hi
    · obtain ⟨u, _, rfl⟩ := exists_exteriorVertex h
      exact Multigraph.mem_oldLift_inl.mpr u.property

theorem blocks_disjoint_exceptional :
    Disjoint (univ.biUnion B.blockShore) B.exceptionalShore := by
  refine disjoint_left.mpr (fun v hv he => ?_)
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
  obtain ⟨u, hu, rfl⟩ := exists_exteriorVertex he
  have hui := (mem_augmentedShore_image _ u).mp hi
  exact (B.partition.partition u).mpr ⟨_, (B.partition.blockIndex.symm i).property, hui⟩ hu

private theorem coveredCount_blockUnion (C : (J).ColouringOn B.completedBoundary q) (a : Fin q) :
    C.coveredCount a (univ.biUnion B.blockShore) = ∑ i, C.coveredCount a (B.blockShore i) := by
  unfold Multigraph.ColouringOn.coveredCount
  rw [filter_biUnion]
  apply card_biUnion
  intro i _ j _ hij
  exact (B.blockShore_disjoint hij).mono (filter_subset _ _) (filter_subset _ _)

private theorem coveredCount_exceptional (hreg : R.Regular q)
    (C : (J).ColouringOn B.completedBoundary q) (a : Fin q) :
    C.coveredCount a B.exceptionalShore = B.exceptionalShore.card := by
  unfold Multigraph.ColouringOn.coveredCount
  rw [filter_eq_self.mpr]
  intro v hv
  obtain ⟨u, hu, rfl⟩ := exists_exteriorVertex hv
  exact C.coverage_of_full_degree (B.completedBoundary_degree_exceptional hreg u hu) a

theorem extraBlock_common_parity (hreg : R.Regular q)
    (C : (J).ColouringOn B.completedBoundary q)
    (hpar : ∀ i a, C.coveredCount a (B.blockShore i) % 2 = (B.blockShore i).card % 2)
    (a b : Fin q) :
    C.coveredCount a (OldExterior (F := F))ᶜ % 2 =
      C.coveredCount b (OldExterior (F := F))ᶜ % 2 := by
  have hpSum : (∑ i, C.coveredCount a (B.blockShore i)) ≡
      (∑ i, C.coveredCount b (B.blockShore i)) [MOD 2] :=
    Nat.ModEq.sum fun i _ => (hpar i a).trans (hpar i b).symm
  have hpOut (i : Fin q) :
      C.coveredCount i (OldExterior (F := F)) =
        (∑ j, C.coveredCount i (B.blockShore j)) + B.exceptionalShore.card := by
    rw [B.exterior_decomposition, C.coveredCount_union i B.blocks_disjoint_exceptional,
      B.coveredCount_blockUnion, B.coveredCount_exceptional hreg]
  have ha := C.coveredCount_add_compl a (OldExterior (F := F))
  have hb := C.coveredCount_add_compl b (OldExterior (F := F))
  rw [hpOut, C.coveredCount_univ] at ha hb
  change _ % 2 = _ % 2 at hpSum
  omega

private theorem sideDegree (hreg : R.Regular q) (i : Fin B.partition.blocks.card) (t : Bool)
    (v : V ⊕ (X).PrivateLeaves q A.seedᶜ) (hv : v ∈ B.sideShore i t) :
    (J).degree v = q := by
  obtain ⟨u, _, rfl⟩ := exists_exteriorVertex hv
  exact augmented_degree_exterior hreg u

private theorem signed_remaining_degrees (i : Fin B.partition.blocks.card)
    (hfix : CoverCell.flipped (B.cell i) ≠ B.cell i) :
    ∑ v ∈ B.sideShore i false, ((J).onEdges B.completedBoundaryᶜ).degree v =
      ∑ v ∈ B.sideShore i true, ((J).onEdges B.completedBoundaryᶜ).degree v := by
  apply ((J).onEdges B.completedBoundaryᶜ).sum_degree_eq_of_crossing _ _ (B.sideShore_disjoint hfix)
  intro e he
  have he' : (J).tail e.val ∈ B.blockShore i ∨ (J).head e.val ∈ B.blockShore i := by
    rcases he with h | h | h | h
    · exact Or.inl (B.sideShore_subset i false h)
    · exact Or.inr (B.sideShore_subset i false h)
    · exact Or.inl (B.sideShore_subset i true h)
    · exact Or.inr (B.sideShore_subset i true h)
  obtain ⟨j, hj⟩ := B.mem_completedBoundary_compl.mp e.property
  have hij : i = j := by
    by_contra hn
    have hdis := disjoint_left.mp (B.blockShore_disjoint hn)
    exact he'.elim (fun h => hdis h (B.internalCopies_endpoints hj).1)
      (fun h => hdis h (B.internalCopies_endpoints hj).2)
  subst j
  rw [B.internalCopies_eq, if_neg hfix] at hj
  exact (J).mem_betweenEdges.mp hj

/-- Balance the partially coloured graph, retaining all parities and
obtaining the per-colour omission bound 12h+10. -/
theorem exists_balancedBoundary (balance : ColourClassBalancing) (hμ : 0 < μ)
    (hreg : R.Regular q) (C : (J).ColouringOn B.completedBoundary q)
    (hpar : ∀ i a, C.coveredCount a (B.blockShore i) % 2 = (B.blockShore i).card % 2) :
    ∃ D : (J).ColouringOn B.completedBoundary q,
      (∀ i a, D.coveredCount a (B.blockShore i) % 2 = (B.blockShore i).card % 2) ∧
      (∀ i, CoverCell.flipped (B.cell i) ≠ B.cell i → ∀ a,
        (D.coveredCount a (B.sideShore i true) : ℤ) - D.coveredCount a (B.sideShore i false) =
        ((B.sideShore i true).card : ℤ) - (B.sideShore i false).card) ∧
      ∀ T a, (D.coveredCount a T : ℝ) ≤ 12 * B.partition.loss + 10 := by
  let d (j : Fin B.signedIndices.card) :=
    ((B.sideShore (B.signedIndex.symm j).val true).card : ℤ) -
      (B.sideShore (B.signedIndex.symm j).val false).card
  obtain ⟨D, _, hsigned, hplain, hdiff, hspread⟩ := balance C B.balancingPart d
    (B.balancing_saturation hreg C)
    (fun j a b => by rw [B.balancing_signedBlock]; exact (hpar _ a).trans (hpar _ b).symm)
    (fun j => Fin.lastCases (fun a b => by
      rw [B.balancing_extraBlock]; exact B.extraBlock_common_parity hreg C hpar a b)
      (fun j a b => by rw [B.balancing_ordinaryBlock]; exact (hpar _ a).trans (hpar _ b).symm) j)
    (fun j a => by
      simp_rw [B.balancing_signedSide]
      let i := B.signedIndex.symm j
      have hfix := (mem_filter.mp i.property).2
      have hdis := B.sideShore_disjoint hfix
      apply C.coveredDifference_even a hdis.symm
      rw [union_comm, B.sideShore_union]
      exact hpar i.val a)
    (fun j => by
      simp_rw [B.balancing_signedSide]
      let i := B.signedIndex.symm j
      have hfix := (mem_filter.mp i.property).2
      exact C.sum_coveredDifference _ _ (B.sideDegree hreg i.val true) (B.sideDegree hreg i.val false)
        (B.signed_remaining_degrees i.val hfix).symm)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i a
    by_cases hfix : CoverCell.flipped (B.cell i) = B.cell i
    · let t : ↥B.ordinaryIndices := ⟨i, mem_filter.mpr ⟨mem_univ _, hfix⟩⟩
      have h := hplain (B.ordinaryIndex t).castSucc a
      rw [B.balancing_ordinaryBlock, Equiv.symm_apply_apply] at h
      exact h.trans (hpar i a)
    · let t : ↥B.signedIndices := ⟨i, mem_filter.mpr ⟨mem_univ _, hfix⟩⟩
      have h := hsigned (B.signedIndex t) a
      rw [B.balancing_signedBlock, Equiv.symm_apply_apply] at h
      exact h.trans (hpar i a)
  · intro i hfix a
    let t : ↥B.signedIndices := ⟨i, mem_filter.mpr ⟨mem_univ _, hfix⟩⟩
    have h := hdiff (B.signedIndex t) a
    simp only [B.balancing_signedSide, d, Equiv.symm_apply_apply] at h
    exact h
  · intro T a
    have hsp (i j : Fin q) : (D.edgeCount i : ℝ) ≤ D.edgeCount j + (5 : ℝ) := by
      exact_mod_cast (hspread i j).trans (Nat.add_le_add_left B.balancing_parts_le _)
    have h := D.coveredCount_le_of_balanced_global T (B.completedBoundary_size hμ hreg) hsp a
    linarith

end Stiebitz.OutsideApplication
