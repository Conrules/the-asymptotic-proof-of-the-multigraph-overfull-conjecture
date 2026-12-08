import StiebitzOverfull.RegularOutsideSetup
import StiebitzOverfull.RegularBipartiteArithmetic

/-! Greedy insertion and edge count for the augmented large-prefix boundary. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz

namespace Multigraph.ExactInclusion

variable {V E W F X K : Type} {G : Multigraph V E} {H : Multigraph W F} {J : Multigraph X K}
  {S : Finset E}

/-- An exact inclusion followed by an ordinary embedding remains exact on its image. -/
noncomputable def mapTo (I : H.ExactInclusion G S) (ι : G.Embedding J) :
    H.ExactInclusion J (S.map ι.edge) where
  vertex := I.vertex.trans ι.vertex
  edge := I.edge.trans (Finset.equivMap ι.edge S)
  tail_eq e := (ι.tail_eq (I.edge e).val).trans (congrArg ι.vertex (I.tail_eq e))
  head_eq e := (ι.head_eq (I.edge e).val).trans (congrArg ι.vertex (I.head_eq e))

/-- Transport just the selected copies while keeping the vertex map fixed. -/
def castCopies (I : H.ExactInclusion G S) {T : Finset E} (h : S = T) : H.ExactInclusion G T where
  vertex := I.vertex
  edge := I.edge.trans (CoverCell.equalSetEquiv h)
  tail_eq e := I.tail_eq e
  head_eq e := I.head_eq e

end Multigraph.ExactInclusion

namespace OutsideApplication

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} {A : ReserveApplication P R q μ}
variable {F : CriticalPrefix (R.withoutInside A.seed) q} (B : OutsideApplication A F)

local notation "J" => augmented (F := F)
local notation "X" => flatGraph (F := F)
local notation "G" => outsidePrefix R F

noncomputable local instance outsideDecidableEqGreedy : DecidableEq ((X).PrivateLeafCopies q A.seedᶜ) := Classical.decEq _

noncomputable def ordinaryInclusion (i : Fin B.partition.blocks.card)
    (hfix : CoverCell.flipped (B.cell i) = B.cell i) :
    ((G).induce (B.shore i)).ExactInclusion J (B.internalCopies i) := by
  classical
  refine (((G).induceExactInclusion (B.shore i)).mapTo (exteriorEmbedding (F := F))).castCopies ?_
  unfold internalCopies
  rw [if_pos hfix]

noncomputable def bipartiteInclusion (i : Fin B.partition.blocks.card)
    (hfix : CoverCell.flipped (B.cell i) ≠ B.cell i) :
    (CoverCell.bipartiteBlock (B.cell i) G).ExactInclusion J (B.internalCopies i) := by
  classical
  refine ((CoverCell.bipartiteExactInclusion (B.cell i) G
    (B.partition.bipartite_disjoint _ (B.partition.blockIndex.symm i).property hfix))
      |>.mapTo (exteriorEmbedding (F := F))).castCopies ?_
  unfold internalCopies
  rw [if_neg hfix]

theorem augmentedShore_eq_map (S : Finset ↥A.seedᶜ) :
    augmentedShore (F := F) S = S.map (exteriorEmbedding (F := F)).vertex := by
  unfold augmentedShore liftExterior Multigraph.oldLift
  exact map_map _ _ _

theorem exists_exteriorVertex {S : Finset ↥A.seedᶜ} {v : V ⊕ (X).PrivateLeaves q A.seedᶜ}
    (hv : v ∈ augmentedShore (F := F) S) : ∃ u ∈ S, Sum.inl u.val = v := by
  rw [augmentedShore_eq_map] at hv
  exact mem_map.mp hv

theorem blockShore_disjoint {i j : Fin B.partition.blocks.card} (hij : i ≠ j) :
    Disjoint (B.blockShore i) (B.blockShore j) := by
  rw [B.blockShore_eq, B.blockShore_eq]
  apply disjoint_left.mpr
  intro v hi hj
  exact hij (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))

theorem internalCopies_endpoints {i : Fin B.partition.blocks.card} {e : (X).PrivateLeafCopies q A.seedᶜ}
    (he : e ∈ B.internalCopies i) : (J).tail e ∈ B.blockShore i ∧ (J).head e ∈ B.blockShore i := by
  rw [B.internalCopies_eq] at he
  by_cases hfix : CoverCell.flipped (B.cell i) = B.cell i
  · rw [if_pos hfix] at he
    exact (J).mem_insideEdges.mp he
  · rw [if_neg hfix] at he
    rw [← B.sideShore_union i]
    exact ((J).mem_betweenEdges.mp he).elim (fun h => ⟨mem_union_left _ h.1, mem_union_right _ h.2⟩)
      (fun h => ⟨mem_union_right _ h.1, mem_union_left _ h.2⟩)

theorem internalCopies_disjoint {i j : Fin B.partition.blocks.card} (hij : i ≠ j) :
    Disjoint (B.internalCopies i) (B.internalCopies j) :=
  disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp (B.blockShore_disjoint hij) (B.internalCopies_endpoints hi).1 (B.internalCopies_endpoints hj).1

theorem mem_completedBoundary {e : (X).PrivateLeafCopies q A.seedᶜ} :
    e ∈ B.completedBoundary ↔ ∀ i, e ∉ B.internalCopies i := by
  classical
  simp [completedBoundary]

theorem mem_completedBoundary_compl {e : (X).PrivateLeafCopies q A.seedᶜ} :
    e ∈ B.completedBoundaryᶜ ↔ ∃ i, e ∈ B.internalCopies i := by
  simp [B.mem_completedBoundary]

theorem initialEdges_subset : B.initialEdges ⊆ B.completedBoundary := by
  intro e he
  apply B.mem_completedBoundary.mpr
  intro i hi
  obtain ⟨ht, hh⟩ := B.internalCopies_endpoints hi
  rw [B.blockShore_eq] at ht hh
  simp only [initialEdges, Multigraph.boundaryCopies, mem_filter, mem_univ, true_and] at he
  exact he ⟨i, (mem_filter.mp ht).2, (mem_filter.mp hh).2⟩

theorem exists_block_of_inserted {e : (X).PrivateLeafCopies q A.seedᶜ}
    (he : e ∈ B.completedBoundary \ B.initialEdges) :
    ∃ i, (J).tail e ∈ B.blockShore i ∧ (J).head e ∈ B.blockShore i := by
  classical
  have hn := (mem_sdiff.mp he).2
  simp only [initialEdges, Multigraph.boundaryCopies, mem_filter, mem_univ, true_and, not_not] at hn
  obtain ⟨i, ht, hh⟩ := hn
  exact ⟨i, B.blockShore_eq i ▸ mem_filter.mpr ⟨mem_univ _, ht⟩,
    B.blockShore_eq i ▸ mem_filter.mpr ⟨mem_univ _, hh⟩⟩

theorem retained_degree_eq (i : Fin B.partition.blocks.card) {v : V ⊕ (X).PrivateLeaves q A.seedᶜ}
    (hv : v ∈ B.blockShore i) :
    ((J).onEdges B.completedBoundaryᶜ).degree v = ((J).onEdges (B.internalCopies i)).degree v := by
  rw [(J).onEdges_degree, (J).onEdges_degree]
  congr 1
  ext e
  simp only [mem_inter, B.mem_completedBoundary_compl]
  refine ⟨?_, fun ⟨he, hs⟩ => ⟨he, i, hs⟩⟩
  rintro ⟨he, j, hj⟩
  have vj : v ∈ B.blockShore j := ((J).mem_incidentEdges.mp he).elim
    (fun h => h ▸ (B.internalCopies_endpoints hj).1)
    (fun h => h ▸ (B.internalCopies_endpoints hj).2)
  by_cases hij : i = j
  · exact ⟨he, hij ▸ hj⟩
  · exact (disjoint_left.mp (B.blockShore_disjoint hij) hv vj).elim

set_option maxHeartbeats 550000 in
theorem retained_degree_ge (i : Fin B.partition.blocks.card) {v : V ⊕ (X).PrivateLeaves q A.seedᶜ}
    (hv : v ∈ B.blockShore i) :
    (q : ℝ) - μ * B.partition.loss ≤ (((J).onEdges (B.internalCopies i)).degree v : ℝ) := by
  obtain ⟨u, hu, rfl⟩ := exists_exteriorVertex hv
  have hS := (B.partition.blockIndex.symm i).property
  have hproj := B.partition.projection (B.shore i) hS
  by_cases hfix : CoverCell.flipped (B.cell i) = B.cell i
  · let w : ↥(B.shore i) := ⟨u, hu⟩
    let I := B.ordinaryInclusion i hfix
    have hdeg : (q : ℝ) - μ * B.partition.loss ≤ (((G).induce (B.shore i)).degree w : ℝ) := by
      have transfer (S : Finset ↥A.seedᶜ) (hS' : S = B.shore i)
          (hh : ∀ x : ↥S, (q : ℝ) - μ * B.partition.loss ≤ (((G).induce S).degree x : ℝ)) :
          (q : ℝ) - μ * B.partition.loss ≤ (((G).induce (B.shore i)).degree w : ℝ) := by
        subst S
        exact hh w
      exact transfer _ hproj (B.partition.ordinary_degree _ hS hfix)
    have he : I.vertex w = Sum.inl u.val := by
      rfl
    simpa only [I.degree_eq w, he] using hdeg
  · have hu' : u ∈ CoverCell.side (B.cell i) false ∨ u ∈ CoverCell.side (B.cell i) true := by
      rw [← mem_union, ← CoverCell.project_eq_union_sides, hproj]
      exact hu
    let w := CoverCell.bipartiteVertex (B.cell i) u hu'
    let I := B.bipartiteInclusion i hfix
    have hdeg := B.partition.bipartite_degree _ hS hfix w
    have he : I.vertex w = Sum.inl u.val := by
      change Sum.inl (CoverCell.bipartiteValue (B.cell i) w).val = _
      exact congrArg (fun z : ↥A.seedᶜ => Sum.inl z.val) (CoverCell.bipartiteValue_vertex (B.cell i) u hu')
    simpa only [I.degree_eq w, he] using hdeg

theorem completedBoundary_degree_le (hreg : R.Regular q)
    (i : Fin B.partition.blocks.card) {v : V ⊕ (X).PrivateLeaves q A.seedᶜ} (hv : v ∈ B.blockShore i) :
    (((J).onEdges B.completedBoundary).degree v : ℝ) ≤ (μ : ℝ) * B.partition.loss := by
  have hdeg : (J).degree v = q := by
    obtain ⟨u, _, rfl⟩ := exists_exteriorVertex hv
    exact augmented_degree_exterior hreg u
  have hs := (J).onEdges_degree_add_compl B.completedBoundary v
  rw [hdeg, B.retained_degree_eq i hv] at hs
  have hs' : (((J).onEdges B.completedBoundary).degree v : ℝ) +
      ((J).onEdges (B.internalCopies i)).degree v = q := by exact_mod_cast hs
  linarith [B.retained_degree_ge i hv]

theorem loss_mul_lt_half (hμ : 0 < μ) (hq : 0 < q) :
    2 * (μ : ℝ) * B.partition.loss < q := by
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs := B.partition.loss_small.trans (mul_le_mul_of_nonneg_right
    (regularSecondError_le α η B.b B.L).1 (Nat.cast_nonneg ((G).order) : (0 : ℝ) ≤ (G).order))
  have horder : ((G).order : ℝ) = A.seedᶜ.card := by
    exact_mod_cast Fintype.card_coe A.seedᶜ
  rw [horder] at hs
  have ht := mul_le_mul_of_nonneg_left B.size_upper (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  have hreal : B.partition.loss ≤ (41 / 10000 : ℝ) * ((q : ℝ) / μ) := by linarith only [hs, ht]
  have hu := mul_le_mul_of_nonneg_right hreal hμ'.le
  rw [mul_assoc, div_mul_cancel₀ _ hμ'.ne'] at hu
  linarith only [hu, hq']

/-- Extend the original boundary colouring by all within-side copies. The
only uncoloured copies are the actual retained block graphs. -/
theorem exists_greedyBoundary (hμ : 0 < μ) (hreg : R.Regular q)
    (C : (J).ColouringOn B.initialEdges q) :
    ∃ D : (J).ColouringOn B.completedBoundary q, ∀ e : ↥B.initialEdges,
      D.colour ⟨e.val, B.initialEdges_subset e.property⟩ = C.colour e := by
  classical
  let added := B.completedBoundary \ B.initialEdges
  have heq : B.initialEdges ∪ added = B.completedBoundary := by
    ext e
    have h := B.initialEdges_subset (x := e)
    simp [added]
    tauto
  have hq := prefix_budget_pos (F := F) hreg
  obtain ⟨D, hD⟩ := C.greedy_insert added hq (by
    intro e he
    rw [heq]
    obtain ⟨i, ht, hh⟩ := B.exists_block_of_inserted he
    exact_mod_cast (show (((J).onEdges B.completedBoundary).degree ((J).tail e) : ℝ) +
      ((J).onEdges B.completedBoundary).degree ((J).head e) < q by
        linarith [B.completedBoundary_degree_le hreg i ht, B.completedBoundary_degree_le hreg i hh,
          B.loss_mul_lt_half hμ hq]))
  have transport (U : Finset ((X).PrivateLeafCopies q A.seedᶜ))
      (hU : B.initialEdges ∪ added = U) (hsub : B.initialEdges ⊆ U) :
      ∀ e : ↥B.initialEdges, ((hU ▸ D : (J).ColouringOn U q)).colour ⟨e.val, hsub e.property⟩ = C.colour e := by
    subst U
    exact hD
  exact ⟨heq ▸ D, transport _ heq B.initialEdges_subset⟩

end OutsideApplication
end Stiebitz

