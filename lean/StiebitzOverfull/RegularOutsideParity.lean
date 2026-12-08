import StiebitzOverfull.RegularOutsideGreedy

/-! Parity and size of the augmented boundary after same-side insertion. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] {G : Multigraph V E} {q : ℕ}
  {S T : Finset E}

/-- If the monochromatic edges crossing a shore stay unchanged, its covered
vertex count changes by an even number. -/
theorem ColouringOn.covered_parity_of_extension (C : G.ColouringOn S q)
    (D : G.ColouringOn T q) (hsub : S ⊆ T)
    (hkeep : ∀ e : ↥S, D.colour ⟨e.val, hsub e.property⟩ = C.colour e)
    (A : Finset V)
    (hcut : ∀ e ∈ T, (G.tail e ∈ A ∧ G.head e ∉ A) ∨ (G.tail e ∉ A ∧ G.head e ∈ A) → e ∈ S)
    (i : Fin q) : D.coveredCount i A % 2 = C.coveredCount i A % 2 := by
  let K := (C.colourGraph i).cutEdges A
  let L := (D.colourGraph i).cutEdges A
  let j (e : ↥K) : ↥T := ⟨e.val.val.val, hsub e.val.val.property⟩
  let jf (e : ↥K) : ↥(univ.filter fun e : ↥T => D.colour e = i) :=
    ⟨j e, mem_filter.mpr ⟨mem_univ _, (hkeep e.val.val).trans (mem_filter.mp e.val.property).2⟩⟩
  let f (e : ↥K) : ↥L := ⟨jf e, (D.colourGraph i).mem_cutEdges.mpr
    ((C.colourGraph i).mem_cutEdges.mp e.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e e' he
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg
        (fun e : ↥L => e.val.val.val) he)))
    · intro e
      have he := (D.colourGraph i).mem_cutEdges.mp e.property
      have hs := hcut e.val.val.val e.val.val.property he
      let k : ↥S := ⟨e.val.val.val, hs⟩
      have hk : C.colour k = i := (hkeep k).symm.trans (mem_filter.mp e.val.property).2
      let kf : ↥(univ.filter fun f : ↥S => C.colour f = i) :=
        ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
      refine ⟨⟨kf, (C.colourGraph i).mem_cutEdges.mpr he⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (Subtype.ext rfl))
  have hcard : K.card = L.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective f hf)
  unfold coveredCount
  rw [C.card_covered, D.card_covered]
  change (_ + L.card) % 2 = (_ + K.card) % 2
  omega

end Stiebitz.Multigraph

namespace Stiebitz.OutsideApplication

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} {A : ReserveApplication P R q μ}
variable {F : CriticalPrefix (R.withoutInside A.seed) q} (B : OutsideApplication A F)

local notation "J" => augmented (F := F)
local notation "X" => flatGraph (F := F)
local notation "G" => outsidePrefix R F

noncomputable local instance outsideDecidableEqParity : DecidableEq ((X).PrivateLeafCopies q A.seedᶜ) := Classical.decEq _

theorem block_parity_of_greedy (C : (J).ColouringOn B.initialEdges q)
    (D : (J).ColouringOn B.completedBoundary q)
    (hkeep : ∀ e : ↥B.initialEdges,
      D.colour ⟨e.val, B.initialEdges_subset e.property⟩ = C.colour e)
    (i : Fin B.partition.blocks.card) (a : Fin q) :
    D.coveredCount a (B.blockShore i) % 2 = C.coveredCount a (B.blockShore i) % 2 := by
  apply C.covered_parity_of_extension D B.initialEdges_subset hkeep (B.blockShore i) _ a
  intro e he hc
  by_contra hn
  obtain ⟨j, hj₁, hj₂⟩ := B.exists_block_of_inserted (mem_sdiff.mpr ⟨he, hn⟩)
  by_cases hij : i = j
  · subst j
    exact hc.elim (fun h => h.2 hj₂) (fun h => h.1 hj₁)
  · exact hc.elim (fun h => disjoint_left.mp (B.blockShore_disjoint hij) h.1 hj₁)
      (fun h => disjoint_left.mp (B.blockShore_disjoint hij) h.2 hj₂)

theorem augmented_edge_exterior (e : (X).PrivateLeafCopies q A.seedᶜ) :
    (J).tail e ∈ Multigraph.oldLift A.seedᶜ _ ∨ (J).head e ∈ Multigraph.oldLift A.seedᶜ _ := by
  rcases e with e | (i | s)
  · change Sum.inl ((X).tail e) ∈ Multigraph.oldLift A.seedᶜ _ ∨
      Sum.inl ((X).head e) ∈ Multigraph.oldLift A.seedᶜ _
    simpa only [Multigraph.mem_oldLift_inl] using flat_edge_exterior (F := F) e
  · exact isEmptyElim i
  · refine Or.inl ?_
    have hv : s.2.1.1 = s.1 := by
      by_contra hn
      have hs := s.2.2.isLt
      simp [Multigraph.privateLeafSlot, hn] at hs
    have hmem : s.2.1.1 ∈ A.seedᶜ := by
      by_contra hn
      have hl := s.2.1.2.isLt
      simp [hn] at hl
    change Sum.inl s.1 ∈ Multigraph.oldLift A.seedᶜ _
    exact Multigraph.mem_oldLift_inl.mpr (hv ▸ hmem)

theorem completedBoundary_degree_exceptional (hreg : R.Regular q)
    (u : ↥A.seedᶜ) (hu : u ∈ B.partition.exceptional) :
    ((J).onEdges B.completedBoundary).degree (Sum.inl u.val) = q := by
  rw [(J).onEdges_degree]
  have hinc : (J).incidentEdges (Sum.inl u.val) ⊆ B.completedBoundary := by
    intro e he
    apply B.mem_completedBoundary.mpr
    intro i hi
    have hv : Sum.inl u.val ∈ B.blockShore i := ((J).mem_incidentEdges.mp he).elim
      (fun h => h ▸ (B.internalCopies_endpoints hi).1)
      (fun h => h ▸ (B.internalCopies_endpoints hi).2)
    have hi' : u ∈ B.shore i := (mem_augmentedShore_image (B.shore i) u).mp hv
    exact (B.partition.partition u).mpr ⟨_, (B.partition.blockIndex.symm i).property, hi'⟩ hu
  rw [inter_eq_left.mpr hinc]
  exact augmented_degree_exterior hreg u

set_option maxHeartbeats 600000 in
/-- The actual augmented partial colouring has at most 6qh copies. -/
theorem completedBoundary_size (hμ : 0 < μ) (hreg : R.Regular q) :
    (B.completedBoundary.card : ℝ) ≤ (q : ℝ) * (6 * B.partition.loss) := by
  classical
  let H := (J).onEdges B.completedBoundary
  let O := Multigraph.oldLift A.seedᶜ ((X).PrivateLeaves q A.seedᶜ)
  have hs := H.card_edges_le_sum_over_cover O
    (fun e => augmented_edge_exterior (F := F) e.val)
  rw [Fintype.card_coe] at hs
  have hs' : (B.completedBoundary.card : ℝ) ≤ ∑ v ∈ O, (H.degree v : ℝ) := by exact_mod_cast hs
  unfold O Multigraph.oldLift at hs'
  rw [Finset.sum_map] at hs'
  change (B.completedBoundary.card : ℝ) ≤ ∑ v ∈ A.seedᶜ, (H.degree (Sum.inl v) : ℝ) at hs'
  rw [← (A.seedᶜ).sum_coe_sort (fun v => (H.degree (Sum.inl v) : ℝ))] at hs'
  have hdeg (v : ↥A.seedᶜ) :
      (H.degree (Sum.inl v.val) : ℝ) ≤
        (if v ∈ B.partition.exceptional then (q : ℝ) else 0) + μ * B.partition.loss := by
    by_cases hv : v ∈ B.partition.exceptional
    · rw [if_pos hv]
      change (((J).onEdges B.completedBoundary).degree (Sum.inl v.val) : ℝ) ≤ _
      rw [B.completedBoundary_degree_exceptional hreg v hv]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg μ) B.partition.loss_nonneg)
    · rw [if_neg hv, zero_add]
      obtain ⟨S, hS, hvS⟩ := (B.partition.partition v).mp hv
      let i := B.partition.blockIndex ⟨S, hS⟩
      have hi : B.shore i = S := by
        unfold shore i
        rw [Equiv.symm_apply_apply]
      have hv' : Sum.inl v.val ∈ B.blockShore i := by
        apply (mem_augmentedShore_image (B.shore i) v).mpr
        rw [hi]
        exact hvS
      exact B.completedBoundary_degree_le hreg i hv'
  have ht := Finset.sum_le_sum (s := (univ : Finset ↥A.seedᶜ)) (fun v _ => hdeg v)
  have hex : (univ.filter fun v => v ∈ B.partition.exceptional) = B.partition.exceptional := by ext; simp
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_coe,
    hex, nsmul_eq_mul, nsmul_eq_mul] at ht
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hm := mul_le_mul_of_nonneg_right B.size_upper
    (mul_nonneg (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ) B.partition.loss_nonneg)
  have hm' : (A.seedᶜ.card : ℝ) * ((μ : ℝ) * B.partition.loss) ≤ (41 / 10 : ℝ) * q * B.partition.loss := by
    calc
      _ ≤ _ := hm
      _ = _ := by field_simp
  have he := mul_le_mul_of_nonneg_right B.partition.exceptional_size (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have hnonneg := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) B.partition.loss_nonneg
  nlinarith only [hs', ht, he, hm', hnonneg]

end Stiebitz.OutsideApplication
