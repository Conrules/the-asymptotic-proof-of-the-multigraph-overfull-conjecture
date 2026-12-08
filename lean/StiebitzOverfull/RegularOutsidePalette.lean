import StiebitzOverfull.RegularOutsideGreedy
import StiebitzOverfull.RegularBipartitePalette
import StiebitzOverfull.PaletteAssembly

/-! Applying the uniform prescribed-palette theorem to each actual retained block. -/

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

noncomputable local instance outsideDecidableEqPalette : DecidableEq ((X).PrivateLeafCopies q A.seedᶜ) := Classical.decEq _

private theorem ordinaryInclusion_image (i : Fin B.partition.blocks.card)
    (hfix : CoverCell.flipped (B.cell i) = B.cell i) :
    (univ : Finset ↥(B.shore i)).map (B.ordinaryInclusion i hfix).vertex = B.blockShore i := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, _, rfl⟩ := mem_map.mp hv
    exact (mem_augmentedShore_image _ w.val).mpr w.property
  · intro hv
    obtain ⟨w, hw, rfl⟩ := exists_exteriorVertex hv
    exact mem_map.mpr ⟨⟨w, hw⟩, mem_univ _, rfl⟩

private theorem bipartiteInclusion_imageLeft (i : Fin B.partition.blocks.card)
    (hfix : CoverCell.flipped (B.cell i) ≠ B.cell i) :
    (CoverCell.bipartiteLeft (B.cell i)).map (B.bipartiteInclusion i hfix).vertex =
      B.sideShore i false := by
  let hd := B.partition.bipartite_disjoint _ (B.partition.blockIndex.symm i).property hfix
  change (CoverCell.bipartiteLeft (B.cell i)).map
    ((CoverCell.bipartiteExactInclusion (B.cell i) G hd).vertex.trans (exteriorEmbedding (F := F)).vertex) = _
  rw [← map_map, CoverCell.bipartiteVertex_map_left]
  exact (augmentedShore_eq_map _).symm

private theorem bipartiteInclusion_imageRight (i : Fin B.partition.blocks.card)
    (hfix : CoverCell.flipped (B.cell i) ≠ B.cell i) :
    (CoverCell.bipartiteLeft (B.cell i))ᶜ.map (B.bipartiteInclusion i hfix).vertex =
      B.sideShore i true := by
  let hd := B.partition.bipartite_disjoint _ (B.partition.blockIndex.symm i).property hfix
  change (CoverCell.bipartiteLeft (B.cell i))ᶜ.map
    ((CoverCell.bipartiteExactInclusion (B.cell i) G hd).vertex.trans (exteriorEmbedding (F := F)).vertex) = _
  rw [← map_map, CoverCell.bipartiteVertex_map_right]
  exact (augmentedShore_eq_map _).symm

private theorem ambientDegree_of_mem_block (hreg : R.Regular q) (i : Fin B.partition.blocks.card)
    {v : V ⊕ (X).PrivateLeaves q A.seedᶜ} (hv : v ∈ B.blockShore i) : (J).degree v = q := by
  obtain ⟨u, _, rfl⟩ := exists_exteriorVertex hv
  exact augmented_degree_exterior hreg u

private theorem coverLimit (hreg : R.Regular q) (i : Fin B.partition.blocks.card)
    {v : V ⊕ (X).PrivateLeaves q A.seedᶜ} (hv : v ∈ B.blockShore i) :
    (((J).onEdges B.completedBoundary).degree v : ℝ) ≤
      η B.b B.L * μ * B.partition.blockScale (B.shore i) := by
  have h := B.completedBoundary_degree_le hreg i hv
  have ho := B.palette_omissions (B.shore i) (B.partition.blockIndex.symm i).property
  have hl : (B.partition.loss : ℝ) ≤ η B.b B.L * B.partition.blockScale (B.shore i) := by
    linarith [B.partition.loss_nonneg]
  have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg μ)
  nlinarith only [h, hm]

private theorem ordinary_conditions (hreg : R.Regular q) (i : Fin B.partition.blocks.card)
    (hfix : CoverCell.flipped (B.cell i) = B.cell i) (D : (J).ColouringOn B.completedBoundary q)
    (hpar : ∀ a, D.coveredCount a (B.blockShore i) % 2 = (B.blockShore i).card % 2)
    (homit : ∀ a, (D.coveredCount a (B.blockShore i) : ℝ) ≤ 12 * B.partition.loss + 10) :
    PaletteConditions ((G).induce (B.shore i)).degree
      (fun v => (D.coloursAt ((B.ordinaryInclusion i hfix).vertex v))ᶜ)
      .ordinary (η B.b B.L * μ * B.partition.blockScale (B.shore i))
      (η B.b B.L * B.partition.blockScale (B.shore i)) := by
  let I := B.ordinaryInclusion i hfix
  have hv (v : ↥(B.shore i)) : I.vertex v ∈ B.blockShore i :=
    B.ordinaryInclusion_image i hfix ▸ mem_map.mpr ⟨v, mem_univ _, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [D.card_unused_eq_remaining_degree_at (B.ambientDegree_of_mem_block hreg i (hv v)),
      B.retained_degree_eq i (hv v), I.degree_eq v]
  · intro v
    rw [card_compl, Fintype.card_fin,
      Nat.sub_sub_self (by simpa using card_le_univ (D.coloursAt (I.vertex v))), D.card_coloursAt]
    exact B.coverLimit hreg i (hv v)
  · intro a
    change Even (univ.filter fun u : ↥(B.shore i) => a ∈ (D.coloursAt (I.vertex u))ᶜ).card ∧ _
    simp only [mem_compl, not_not]
    have transport (p : (V ⊕ (X).PrivateLeaves q A.seedᶜ) → Prop) [DecidablePred p] :
        ((univ : Finset ↥(B.shore i)).filter (fun u => p (I.vertex u))).card =
          ((B.blockShore i).filter p).card := by
      rw [← B.ordinaryInclusion_image i hfix]
      change _ = ((univ.map I.vertex).filter p).card
      rw [filter_map, card_map]
      rfl
    rw [transport (fun v => a ∉ D.coloursAt v), transport (fun v => a ∈ D.coloursAt v)]
    refine ⟨?_, (homit a).trans (B.palette_omissions _ (B.partition.blockIndex.symm i).property)⟩
    have hc := card_filter_add_card_filter_not (s := B.blockShore i) (p := fun v => a ∈ D.coloursAt v)
    have hp := hpar a
    let t := ((B.blockShore i).filter fun v => a ∉ D.coloursAt v).card
    change Even t
    refine ⟨t / 2, ?_⟩
    unfold Multigraph.ColouringOn.coveredCount at hp
    dsimp [t]
    omega

private theorem exact_ordinary (hμ : 0 < μ) (hmult : R.maxMultiplicity ≤ μ) (hreg : R.Regular q)
    (palette : UniformPaletteAt B.β B.b B.L (η B.b B.L) (M B.b B.L))
    (i : Fin B.partition.blocks.card) (hfix : CoverCell.flipped (B.cell i) = B.cell i)
    (D : (J).ColouringOn B.completedBoundary q)
    (hpar : ∀ a, D.coveredCount a (B.blockShore i) % 2 = (B.blockShore i).card % 2)
    (homit : ∀ a, (D.coveredCount a (B.blockShore i) : ℝ) ≤ 12 * B.partition.loss + 10) :
    ((G).induce (B.shore i)).ExactPaletteColourable
      (fun v => (D.coloursAt ((B.ordinaryInclusion i hfix).vertex v))ᶜ) := by
  let H := (G).induce (B.shore i)
  let K := PaletteGeometry.ordinary (V := ↥(B.shore i))
  let I := B.ordinaryInclusion i hfix
  have hS := (B.partition.blockIndex.symm i).property
  have hs : K.scale = B.partition.blockScale (B.shore i) := by
    simp [K, PaletteGeometry.scale, WeightedBlockDecomposition.blockScale, hfix]
  have hwalk (u v : ↥(B.shore i)) :
      B.b * ((G).order : ℝ) ^ (B.L - 1) ≤ (walkCount (H.heavyAdj B.β μ) u B.L v : ℝ) := by
    have transfer (S : Finset ↥A.seedᶜ) (he : S = B.shore i)
        (hh : ∀ x y : ↥S, B.b * ((G).order : ℝ) ^ (B.L - 1) ≤
          (walkCount (((G).induce S).heavyAdj B.β μ) x B.L y : ℝ)) :
        B.b * ((G).order : ℝ) ^ (B.L - 1) ≤ (walkCount (H.heavyAdj B.β μ) u B.L v : ℝ) := by
      subst S
      exact hh u v
    exact transfer _ (B.partition.projection _ hS) (B.partition.ordinary_walks _ hS hfix)
  have hw : K.hasWalks (H.heavyAdj B.β μ) B.b B.L := by
    intro u v _
    have hk : K.scale ≤ (G).order := by
      simpa [K, PaletteGeometry.scale, Multigraph.order] using card_le_univ (B.shore i)
    have hb : 0 ≤ B.b := by rw [B.coefficient]; exact pow_nonneg B.β_pos.le _
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg K.scale)
      (Nat.cast_le.mpr hk) _) hb).trans (hwalk u v)
  have hc := B.ordinary_conditions hreg i hfix D hpar homit
  rw [← hs] at hc
  exact palette H K q μ (fun v => (D.coloursAt (I.vertex v))ᶜ) hμ
    (((G).induce_maxMultiplicity_le (B.shore i)).trans (outside_maxMultiplicity_le (F := F) hmult))
    (hs.symm ▸ B.palette_order _ hS) trivial hw hc

set_option maxHeartbeats 650000 in
private theorem exact_bipartite (hμ : 0 < μ) (hmult : R.maxMultiplicity ≤ μ) (hreg : R.Regular q)
    (palette : UniformPaletteAt B.β B.b B.L (η B.b B.L) (M B.b B.L))
    (i : Fin B.partition.blocks.card) (hfix : CoverCell.flipped (B.cell i) ≠ B.cell i)
    (D : (J).ColouringOn B.completedBoundary q)
    (hbal : ∀ a, (D.coveredCount a (B.sideShore i true) : ℤ) - D.coveredCount a (B.sideShore i false) =
      ((B.sideShore i true).card : ℤ) - (B.sideShore i false).card)
    (homit : ∀ T a, (D.coveredCount a T : ℝ) ≤ 12 * B.partition.loss + 10) :
    (CoverCell.bipartiteBlock (B.cell i) G).ExactPaletteColourable
      (fun v => (D.coloursAt ((B.bipartiteInclusion i hfix).vertex v))ᶜ) := by
  let H := CoverCell.bipartiteBlock (B.cell i) G
  let L := CoverCell.bipartiteLeft (B.cell i)
  let K := PaletteGeometry.bipartite L
  let I := B.bipartiteInclusion i hfix
  have hS := (B.partition.blockIndex.symm i).property
  have hd := B.partition.bipartite_disjoint _ hS hfix
  have hs : K.scale = B.partition.blockScale (B.shore i) := by
    change max L.card Lᶜ.card = _
    unfold L
    rw [CoverCell.bipartiteLeft_card, CoverCell.bipartiteLeft_compl_card,
      Fintype.card_coe, Fintype.card_coe, WeightedBlockDecomposition.blockScale, if_neg hfix]
  have hw : K.hasWalks (H.heavyAdj B.β μ) B.b B.L := by
    rintro (u | u) (v | v) hv
    · exact (hv.2 (CoverCell.bipartiteLeft_inl _ _)).elim
    · have hk : K.scale ≤ (G).order := by
        rw [hs]
        exact (B.partition.blockScale_le_card hS).trans (card_le_univ _)
      have hb : 0 ≤ B.b := by rw [B.coefficient]; exact pow_nonneg B.β_pos.le _
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg K.scale)
        (Nat.cast_le.mpr hk) _) hb).trans (B.partition.bipartite_walks _ hS hfix u v)
    · exact (CoverCell.bipartiteLeft_not_inr _ _ hv.1).elim
    · exact (CoverCell.bipartiteLeft_not_inr _ _ hv.1).elim
  have hv (v) : I.vertex v ∈ B.blockShore i := by
    rw [← B.sideShore_union i]
    by_cases ht : v ∈ L
    · exact mem_union_left _ (B.bipartiteInclusion_imageLeft i hfix ▸ mem_map.mpr ⟨v, ht, rfl⟩)
    · exact mem_union_right _ (B.bipartiteInclusion_imageRight i hfix ▸
        mem_map.mpr ⟨v, mem_compl.mpr ht, rfl⟩)
  have hlim := B.palette_omissions _ hS
  have hc := I.bipartite_palette_conditions_of_remaining D L
    (B.sideShore i false) (B.sideShore i true) (B.bipartiteInclusion_imageLeft i hfix)
    (B.bipartiteInclusion_imageRight i hfix) (fun u => B.ambientDegree_of_mem_block hreg i (hv u))
    (fun u => B.retained_degree_eq i (hv u))
    (η B.b B.L * μ * B.partition.blockScale (B.shore i))
    (η B.b B.L * B.partition.blockScale (B.shore i)) (fun u => B.coverLimit hreg i (hv u))
    (fun a => by have h := hbal a; omega)
    (fun a => (homit _ a).trans hlim) (fun a => (homit _ a).trans hlim)
  rw [← hs] at hc
  exact palette H K q μ (fun v => (D.coloursAt (I.vertex v))ᶜ) hμ
    ((CoverCell.bipartiteBlock_maxMultiplicity_le (B.cell i) G hd).trans
      (outside_maxMultiplicity_le (F := F) hmult)) (hs.symm ▸ B.palette_order _ hS)
    (CoverCell.bipartiteBlock_respects _ _ hd) hw hc

private theorem local_colour_unused {W E' : Type} [DecidableEq W] [Fintype E']
    {H : Multigraph W E'} {i : Fin B.partition.blocks.card}
    (I : H.ExactInclusion J (B.internalCopies i)) (D : (J).ColouringOn B.completedBoundary q)
    (hH : H.ExactPaletteColourable (fun v => (D.coloursAt (I.vertex v))ᶜ)) :
    ∃ C : (J).ColouringOn (B.internalCopies i) q, ∀ v, (C.coloursAt v) ⊆ (D.coloursAt v)ᶜ := by
  obtain ⟨C, hC⟩ := hH
  refine ⟨I.transfer C, ?_⟩
  intro v a ha
  obtain ⟨u, rfl, hu⟩ := (I.transfer_mem_coloursAt C v a).mp ha
  rwa [hC u] at hu

/-- The local colourings glue on the original augmented copies. Restricting
back to the original prefix deletes exactly the private leaves. -/
theorem finish_balancedBoundary (hμ : 0 < μ) (hmult : R.maxMultiplicity ≤ μ) (hreg : R.Regular q)
    (palette : UniformPaletteAt B.β B.b B.L (η B.b B.L) (M B.b B.L))
    (D : (J).ColouringOn B.completedBoundary q)
    (hpar : ∀ i a, D.coveredCount a (B.blockShore i) % 2 = (B.blockShore i).card % 2)
    (hbal : ∀ i, CoverCell.flipped (B.cell i) ≠ B.cell i → ∀ a,
      (D.coveredCount a (B.sideShore i true) : ℤ) - D.coveredCount a (B.sideShore i false) =
      ((B.sideShore i true).card : ℤ) - (B.sideShore i false).card)
    (homit : ∀ T a, (D.coveredCount a T : ℝ) ≤ 12 * B.partition.loss + 10) :
    ((R.withoutInside A.seed).onEdges F.copies).EdgeColorable q := by
  classical
  have hsolve (i : Fin B.partition.blocks.card) :
      ∃ C : (J).ColouringOn (B.internalCopies i) q, ∀ v, (C.coloursAt v) ⊆ (D.coloursAt v)ᶜ := by
    by_cases hfix : CoverCell.flipped (B.cell i) = B.cell i
    · exact B.local_colour_unused (B.ordinaryInclusion i hfix) D
        (B.exact_ordinary hμ hmult hreg palette i hfix D (hpar i) (homit _))
    · exact B.local_colour_unused (B.bipartiteInclusion i hfix) D
        (B.exact_bipartite hμ hmult hreg palette i hfix D (hbal i hfix) homit)
  choose C hC using hsolve
  let plan : (J).PalettePlan q := {
    boundary := B.completedBoundary
    boundaryColouring := D
    count := B.partition.blocks.card
    internal := B.internalCopies
    required := fun i v => (C i).coloursAt v
    cover := by
      intro e
      by_cases he : e ∈ B.completedBoundary
      · exact Or.inl he
      · exact Or.inr (B.mem_completedBoundary_compl.mp (mem_compl.mpr he))
    disjoint_boundary := fun i v => disjoint_compl_right.mono_right (hC i v)
    disjoint_internal := by
      intro i j hij v
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨e, he, _⟩ := (C i).mem_coloursAt.mp ha
      obtain ⟨f, hf, _⟩ := (C j).mem_coloursAt.mp hb
      have hv (k) (x : ↥(B.internalCopies k)) (hx : (J).Incides v x.val) : v ∈ B.blockShore k :=
        hx.elim (fun h => h ▸ (B.internalCopies_endpoints x.property).1)
          (fun h => h ▸ (B.internalCopies_endpoints x.property).2)
      exact disjoint_left.mp (B.blockShore_disjoint hij) (hv i e he) (hv j f hf)
  }
  have hJ := plan.edgeColorable (J) (fun i => ⟨C i, fun _ => rfl⟩)
  exact (R.flatGraphEmbedding (R.insideEdges A.seed)ᶜ F.copies).edgeColorable
    (((X).privateLeafOldEmbedding q A.seedᶜ).edgeColorable hJ)

end Stiebitz.OutsideApplication
