import StiebitzOverfull.RegularBoundaryInputs
import StiebitzOverfull.RegularPaletteEstimates
import StiebitzOverfull.PaletteTransfer

/-! Exact prescribed palettes for the final reserved block in §3. -/

namespace Stiebitz

open Finset
open scoped BigOperators

namespace Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (R : Multigraph V E) (S : Finset V)

/-- The induced graph is an exact inclusion on the internal copies. -/
def induceExactInclusion : (R.induce S).ExactInclusion R (R.insideEdges S) where
  vertex := Function.Embedding.subtype _
  edge := Equiv.refl _
  tail_eq _ := rfl
  head_eq _ := rfl

end Multigraph

private theorem card_subtype_filter {V : Type} [DecidableEq V] (S : Finset V)
    (p : V → Prop) [DecidablePred p] :
    ((univ : Finset ↥S).filter (fun v => p v.val)).card = (S.filter p).card := by
  let i : ↥S ↪ V := Function.Embedding.subtype _
  have h : ((univ : Finset ↥S).filter (fun v => p v.val)).map i = S.filter p := by
    ext v
    simp only [mem_map, mem_filter, mem_univ, true_and, i, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property, hu⟩
    · rintro ⟨hv, hp⟩
      exact ⟨⟨v, hv⟩, hp, rfl⟩
  rw [← h, card_map]

namespace ReserveApplication

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} (A : ReserveApplication P R q μ)

theorem seed_saturated (hreg : R.Regular q)
    (C : R.ColouringOn (R.insideEdges A.seed)ᶜ q) :
    ∀ i v, v ∉ A.seed → i ∈ C.coloursAt v := by
  intro i v hv
  have hcard : (C.coloursAt v).card = Fintype.card (Fin q) := by
    rw [C.card_coloursAt, Fintype.card_fin, R.onEdges_degree]
    have h : R.incidentEdges v ⊆ (R.insideEdges A.seed)ᶜ := by
      intro e he
      apply Finset.mem_compl.mpr
      intro hinside
      obtain ⟨ht, hh⟩ := R.mem_insideEdges.mp hinside
      exact (R.mem_incidentEdges.mp he).elim (fun he' => hv (he' ▸ ht)) (fun he' => hv (he' ▸ hh))
    rw [Finset.inter_eq_left.mpr h]
    exact hreg v
  rw [Finset.eq_univ_of_card _ hcard]
  exact Finset.mem_univ _

/-- The actual exterior colouring produces the correct unused palettes for an
ordinary reserved block. Two-step global balance gives the paper's `6h+4`
per-colour bound. -/
theorem ordinary_seed_palette_conditions (heven : Even R.order) (hreg : R.Regular q)
    (C : R.ColouringOn (R.insideEdges A.seed)ᶜ q)
    (hspread : ∀ i j, (C.edgeCount i : ℝ) ≤ C.edgeCount j + 2) :
    PaletteConditions (R.induce A.seed).degree (fun v => (C.coloursAt v.val)ᶜ)
      .ordinary (η A.b A.L * μ * A.partition.blockScale A.seed)
      (η A.b A.L * A.partition.blockScale A.seed) := by
  let I := R.induceExactInclusion A.seed
  have hsize (v : ↥A.seed) : (C.coloursAt v.val)ᶜ.card = (R.induce A.seed).degree v := by
    have h := C.card_unused_eq_remaining_degree hreg v.val
    rw [compl_compl] at h
    exact h.trans (I.degree_eq v).symm
  have hcast : (A.seed.card : ℝ) ≤ 6 * ((q : ℝ) / μ) :=
    (Nat.cast_le.mpr (Finset.card_le_univ A.seed)).trans A.size_upper
  have hloss := A.partition.loss_nonneg
  have hsum : ((∑ v ∈ A.seed, (R.onEdges (R.insideEdges A.seed)ᶜ).degree v : ℕ) : ℝ)
      ≤ (q : ℝ) * (6 * A.partition.loss) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _v ∈ A.seed, (μ : ℝ) * A.partition.loss :=
        Finset.sum_le_sum fun v hv => A.outside_degree v hv
      _ = (A.seed.card : ℝ) * ((μ : ℝ) * A.partition.loss) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        by_cases hμ : μ = 0
        · simp [hμ]; positivity
        have hμ' : (0 : ℝ) < μ := by exact_mod_cast Nat.pos_of_ne_zero hμ
        have hc := (le_div_iff₀ hμ').mp (show (A.seed.card : ℝ) ≤ 6 * (q : ℝ) / μ by
          rw [mul_div_assoc]; exact hcast)
        have hm := mul_le_mul_of_nonneg_right hc A.partition.loss_nonneg
        nlinarith only [hm]
  refine ⟨hsize, ?_, ?_⟩
  · intro v
    rw [Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self
      (by simpa using (Finset.card_le_univ (C.coloursAt v.val)))]
    rw [C.card_coloursAt]
    have h := A.outside_degree v.val v.property
    have h' := mul_le_mul_of_nonneg_left A.seed_palette_omissions (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
    have hm : 0 ≤ (μ : ℝ) * (5 * A.partition.loss + 4) := by positivity
    change ((R.withoutInside A.seed).degree v.val : ℝ) ≤ _
    nlinarith only [h, h', hm]
  · intro i
    simp only [mem_compl, not_not]
    rw [card_subtype_filter A.seed (fun v => i ∉ C.coloursAt v),
      card_subtype_filter A.seed (fun v => i ∈ C.coloursAt v)]
    refine ⟨C.even_card_missing_inside i A.seed heven (fun v hv => A.seed_saturated hreg C i v hv), ?_⟩
    have h := C.coveredCount_le_of_saturated_compl A.seed hsum (A.seed_saturated hreg C) hspread i
    norm_num at h
    exact (by simpa [Multigraph.ColouringOn.coveredCount] using h :
      ((A.seed.filter fun v => i ∈ C.coloursAt v).card : ℝ) ≤ 6 * A.partition.loss + 4)
      |>.trans A.seed_palette_omissions

/-- Apply the uniform palette conclusion to the actual reserved block of
ordinary type, then extend the balanced exterior colouring. -/
theorem finish_ordinary_of_palette (hμ : 0 < μ) (heven : Even R.order) (hreg : R.Regular q)
    (hmult : R.maxMultiplicity ≤ μ)
    (hfix : CoverCell.flipped (A.partition.cellFor A.seed) = A.partition.cellFor A.seed)
    (C : R.ColouringOn (R.insideEdges A.seed)ᶜ q)
    (hspread : ∀ i j, (C.edgeCount i : ℝ) ≤ C.edgeCount j + 2)
    (hpalette : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F]
      (H : Multigraph W F) (K : PaletteGeometry W) (colours : W → Finset (Fin q)),
      0 < μ → H.maxMultiplicity ≤ μ → M A.b A.L ≤ K.scale → K.respects H.simpleSupport.Adj →
      K.hasWalks (H.heavyAdj A.β μ) A.b A.L →
      PaletteConditions H.degree colours K (η A.b A.L * μ * K.scale) (η A.b A.L * K.scale) →
      H.ExactPaletteColourable colours) :
    R.EdgeColorable q := by
  let H := R.induce A.seed
  let K := PaletteGeometry.ordinary (V := ↥A.seed)
  have hs : K.scale = A.partition.blockScale A.seed := by
    simp [K, PaletteGeometry.scale, WeightedBlockDecomposition.blockScale, hfix]
  have walks (u v : ↥A.seed) :
      A.b * (R.order : ℝ) ^ (A.L - 1) ≤ (walkCount (H.heavyAdj A.β μ) u A.L v : ℝ) := by
    have transfer (U : Finset V) (hU : U = A.seed)
        (h : ∀ x y : ↥U, A.b * (R.order : ℝ) ^ (A.L - 1) ≤
          (walkCount ((R.induce U).heavyAdj A.β μ) x A.L y : ℝ)) :
        A.b * (R.order : ℝ) ^ (A.L - 1) ≤ (walkCount (H.heavyAdj A.β μ) u A.L v : ℝ) := by
      subst U
      exact h u v
    exact transfer _ (A.partition.projection A.seed A.seed_mem)
      (A.partition.ordinary_walks A.seed A.seed_mem hfix)
  have hwalks : K.hasWalks (H.heavyAdj A.β μ) A.b A.L := by
    intro u v _
    have hk : K.scale ≤ R.order := by
      simpa [K, PaletteGeometry.scale, Multigraph.order] using (Finset.card_le_univ A.seed)
    have hb : 0 ≤ A.b := by rw [A.coefficient]; exact pow_nonneg A.β_pos.le _
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg K.scale)
      (Nat.cast_le.mpr hk) _) hb).trans (walks u v)
  have hconditions := A.ordinary_seed_palette_conditions heven hreg C hspread
  rw [← hs] at hconditions
  have exactPalette := hpalette H K (fun v => (C.coloursAt v.val)ᶜ) hμ
    ((R.induce_maxMultiplicity_le A.seed).trans hmult) (hs.symm ▸ A.seed_palette_order) trivial
    hwalks hconditions
  let I : H.ExactInclusion R ((R.insideEdges A.seed)ᶜ)ᶜ := {
    vertex := Function.Embedding.subtype _
    edge := CoverCell.equalSetEquiv (compl_compl (R.insideEdges A.seed)).symm
    tail_eq _ := rfl
    head_eq _ := rfl
  }
  exact I.extend_from_exact_palette C exactPalette

end ReserveApplication

end Stiebitz
