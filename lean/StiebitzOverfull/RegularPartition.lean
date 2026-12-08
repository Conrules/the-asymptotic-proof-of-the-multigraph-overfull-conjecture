import StiebitzOverfull.WeightedBlocks
import StiebitzOverfull.RegularProof
import StiebitzOverfull.RegularEstimates
import StiebitzOverfull.BoundaryContracts

/-!
# Applying the weighted block lemma in the regular proof

The two calls and their parameter order are as in §3. Finite maxima supply a
single degree-to-multiplicity threshold for all palette parameters that arise.
-/

namespace Stiebitz

open Finset
open scoped BigOperators

/-- Tolerance of the second partition, applied outside the reserved block. -/
noncomputable def regularSecondError (α : ℝ) (η : ℝ → ℕ → ℝ) (b : ℝ) (L : ℕ) : ℝ :=
  min (1 / 1000) (min (α / 5) (η b L / 120))

/-- Tolerance of the first partition, chosen after the second deficit constant. -/
noncomputable def regularFirstError (α ζ : ℝ) (η : ℝ → ℕ → ℝ) (b : ℝ) (L : ℕ) : ℝ :=
  min (1 / 1000) (min (ζ / 288) (min (α / 100) (η b L / 144)))

theorem regularSecondError_le (α : ℝ) (η : ℝ → ℕ → ℝ) (b : ℝ) (L : ℕ) :
    regularSecondError α η b L ≤ 1 / 1000 ∧ regularSecondError α η b L ≤ α / 5 ∧
      regularSecondError α η b L ≤ η b L / 120 :=
  ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

theorem regularFirstError_le (α ζ : ℝ) (η : ℝ → ℕ → ℝ) (b : ℝ) (L : ℕ) :
    regularFirstError α ζ η b L ≤ 1 / 1000 ∧ regularFirstError α ζ η b L ≤ ζ / 288 ∧
      regularFirstError α ζ η b L ≤ α / 100 ∧ regularFirstError α ζ η b L ≤ η b L / 144 :=
  ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- The two finite parameter tables and sufficient threshold for both calls. -/
structure RegularPartitionSchedule (α boundaryMin : ℝ) (η : ℝ → ℕ → ℝ) (M : ℝ → ℕ → ℕ) where
  ζ₀ : ℝ
  ζ₁ : ℝ
  positive₀ : 0 < ζ₀
  positive₁ : 0 < ζ₁
  firstTable : Finset (ℝ × ℕ)
  secondTable : Finset (ℝ × ℕ)
  first : WeightedBlockApplication (11 / 2) ζ₀ (regularFirstError α ζ₁ η) firstTable
  second : WeightedBlockApplication (41 / 10) ζ₁ (regularSecondError α η) secondTable
  cutoff : ℕ
  cutoff_ge : 64 ≤ cutoff
  boundary_ge : boundaryMin ≤ (cutoff : ℝ)
  deficit_ge : 4 / ζ₁ ≤ (cutoff : ℝ)
  first_order_ge : ∀ b L, (b, L) ∈ firstTable → 2 * M b L ≤ cutoff
  first_additive_ge : ∀ b L, (b, L) ∈ firstTable → 16 / η b L ≤ (cutoff : ℝ)
  second_order_ge : ∀ b L, (b, L) ∈ secondTable → 10 * M b L ≤ cutoff
  second_additive_ge : ∀ b L, (b, L) ∈ secondTable → 200 / η b L ≤ (cutoff : ℝ)

theorem exists_regularPartitionSchedule (α boundaryMin : ℝ) (η : ℝ → ℕ → ℝ) (M : ℝ → ℕ → ℕ)
    (hα : 0 < α) (hη : ∀ b L, 0 < η b L) : Nonempty (RegularPartitionSchedule α boundaryMin η M) := by
  classical
  obtain ⟨ζ₁, hζ₁, table₁, h₁⟩ := weightedBlock_theorem (41 / 10) (by norm_num) (by norm_num)
    (regularSecondError α η) (fun b L _ _ _ _ => by
      have hpos := hη b L
      exact ⟨by unfold regularSecondError; positivity,
        (regularSecondError_le α η b L).1.trans_lt (by norm_num)⟩)
  obtain ⟨ζ₀, hζ₀, table₀, h₀⟩ := weightedBlock_theorem (11 / 2) (by norm_num) (by norm_num)
    (regularFirstError α ζ₁ η) (fun b L _ _ _ _ => by
      have hpos := hη b L
      exact ⟨by unfold regularFirstError; positivity,
        (regularFirstError_le α ζ₁ η b L).1.trans_lt (by norm_num)⟩)
  let F₀ (p : ℝ × ℕ) := max (2 * M p.1 p.2) ⌈16 / η p.1 p.2⌉₊
  let F₁ (p : ℝ × ℕ) := max (10 * M p.1 p.2) ⌈200 / η p.1 p.2⌉₊
  let D₀ := max (max 64 ⌈boundaryMin⌉₊) (max ⌈4 / ζ₁⌉₊ (max (table₀.sup F₀) (table₁.sup F₁)))
  have hF₀ {p : ℝ × ℕ} (hp : p ∈ table₀) : F₀ p ≤ D₀ :=
    (Finset.le_sup hp).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hF₁ {p : ℝ × ℕ} (hp : p ∈ table₁) : F₁ p ≤ D₀ :=
    (Finset.le_sup hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨{
    ζ₀ := ζ₀, ζ₁ := ζ₁, positive₀ := hζ₀, positive₁ := hζ₁
    firstTable := table₀, secondTable := table₁, first := h₀, second := h₁, cutoff := D₀
    cutoff_ge := (le_max_left 64 _).trans (le_max_left _ _)
    boundary_ge := (Nat.le_ceil boundaryMin).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _)))
    deficit_ge := (Nat.le_ceil (4 / ζ₁)).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    first_order_ge := fun _ _ hp => (le_max_left _ _).trans (hF₀ hp)
    first_additive_ge := fun b L hp => (Nat.le_ceil (16 / η b L)).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans (hF₀ hp)))
    second_order_ge := fun _ _ hp => (le_max_left _ _).trans (hF₁ hp)
    second_additive_ge := fun b L hp => (Nat.le_ceil (200 / η b L)).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans (hF₁ hp)))
  }⟩

namespace Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (R : Multigraph V E)

/-- Degree bound for the two actual types of induced edge restriction. -/
theorem induce_maxDegree_le (S : Finset V) : (R.induce S).maxDegree ≤ R.maxDegree := by
  refine ((R.induce S).maxDegree_le_iff _).2 fun v => ?_
  rw [R.induce_degree]
  exact (Finset.card_le_card Finset.inter_subset_left).trans (R.degree_le_maxDegree v.val)

theorem induce_maxMultiplicity_le (S : Finset V) : (R.induce S).maxMultiplicity ≤ R.maxMultiplicity := by
  refine ((R.induce S).maxMultiplicity_le_iff _).2 fun u v => ?_
  rw [R.induce_multiplicity]
  exact R.multiplicity_le_maxMultiplicity u.val v.val

/-- The small-complement estimate with the real loss from the block lemma. -/
theorem regular_small_complement_real {q μ : ℕ} {h : ℝ} (S : Finset V) (hμ : 0 < μ)
    (hreg : R.Regular q) (hcap : R.maxMultiplicity ≤ μ)
    (hN : (R.order : ℝ) ≤ 6 * ((q : ℝ) / μ)) (hsmall : 2 * μ * Sᶜ.card < q)
    (hh : 0 ≤ h) (hout : ∀ v ∈ S, ((R.withoutInside S).degree v : ℝ) ≤ μ * h) :
    (Sᶜ.card : ℝ) ≤ 12 * h := by
  let m := Sᶜ.card
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hsmall
  have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
  have hl := R.card_cut_lower hreg hcap Sᶜ
  rw [R.cutEdges_compl] at hl
  have hbracket : q ≤ 2 * (q - μ * (m - 1)) := by
    have hm := Nat.mul_le_mul_left μ (Nat.sub_le m 1)
    have hs : 2 * (μ * m) < q := by simpa only [m, Nat.mul_assoc] using hsmall
    omega
  have hlo : (m : ℝ) * q ≤ 2 * ((R.cutEdges S).card : ℝ) := by
    have hnat : m * q ≤ 2 * (R.cutEdges S).card := calc
      _ ≤ m * (2 * (q - μ * (m - 1))) := Nat.mul_le_mul_left m hbracket
      _ = 2 * (m * (q - μ * (m - 1))) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 2 hl
    exact_mod_cast hnat
  have hhi : ((R.cutEdges S).card : ℝ) ≤ (S.card : ℝ) * (μ * h) := by
    rw [R.card_cut_eq_sum_withoutInside_degrees, Nat.cast_sum]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hout
  have hS : (S.card : ℝ) ≤ (R.order : ℝ) := by exact_mod_cast Finset.card_le_univ S
  have hscaled : ((R.cutEdges S).card : ℝ) ≤ 6 * q * h := by
    calc
      _ ≤ (6 * ((q : ℝ) / μ)) * ((μ : ℝ) * h) :=
        hhi.trans (mul_le_mul_of_nonneg_right (hS.trans hN) (mul_nonneg hμ'.le hh))
      _ = _ := by field_simp
  have hfinal : (m : ℝ) * q ≤ (12 * h) * q := by nlinarith only [hlo, hscaled]
  exact le_of_mul_le_mul_right hfinal hq

end Multigraph

namespace WeightedBlockDecomposition

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Multigraph V E} {q μ : ℕ} {K ε b β : ℝ} {L : ℕ}
variable (P : WeightedBlockDecomposition G q μ K ε b β L)

/-- The actual order parameter of an ordinary block or the larger bipartite side. -/
def blockScale (S : Finset V) : ℕ :=
  if CoverCell.flipped (P.cellFor S) = P.cellFor S then S.card else
    max (CoverCell.side (P.cellFor S) false).card (CoverCell.side (P.cellFor S) true).card

omit [DecidableEq E] in
theorem blockScale_lower {S : Finset V} (hS : S ∈ P.blocks) :
    (q : ℝ) / μ - P.loss ≤ (P.blockScale S : ℝ) := by
  by_cases hfix : CoverCell.flipped (P.cellFor S) = P.cellFor S
  · rw [blockScale, if_pos hfix]
    exact P.ordinary_size S hS hfix
  · rw [blockScale, if_neg hfix]
    exact (P.bipartite_size S hS hfix false).trans (Nat.cast_le.mpr (le_max_left _ _))

omit [DecidableEq E] in
theorem blockScale_le_card {S : Finset V} (hS : S ∈ P.blocks) : P.blockScale S ≤ S.card := by
  by_cases hfix : CoverCell.flipped (P.cellFor S) = P.cellFor S
  · simp [blockScale, hfix]
  · rw [blockScale, if_neg hfix]
    calc
      _ ≤ (CoverCell.side (P.cellFor S) false ∪ CoverCell.side (P.cellFor S) true).card :=
        max_le (Finset.card_le_card Finset.subset_union_left) (Finset.card_le_card Finset.subset_union_right)
      _ = S.card := congrArg Finset.card ((CoverCell.project_eq_union_sides _).symm.trans (P.projection S hS))

omit [DecidableEq E] in
theorem block_card_lower {S : Finset V} (hS : S ∈ P.blocks) : (q : ℝ) / μ - P.loss ≤ (S.card : ℝ) :=
  (P.blockScale_lower hS).trans (Nat.cast_le.mpr (P.blockScale_le_card hS))

omit [DecidableEq E] in
theorem blocks_card_le_side_count : P.blocks.card ≤ ∑ S ∈ P.blocks, CoverCell.sideCount (P.cellFor S) := by
  calc
    _ = ∑ _S ∈ P.blocks, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun S _ => by unfold CoverCell.sideCount; split <;> omega)

omit [Fintype V] in
theorem induced_degree_sum (G : Multigraph V E) (S : Finset V) (u : ↥S) :
    (G.induce S).degree u = ∑ v ∈ S, G.multiplicity u.val v := by
  rw [Multigraph.degree_eq_sum_multiplicity]
  simp_rw [G.induce_multiplicity]
  exact S.sum_coe_sort _

private theorem bipartite_degree_sum_left (G : Multigraph V E) (C : Finset (DoubleVertex V))
    (hdisj : Disjoint (CoverCell.side C false) (CoverCell.side C true)) (u : ↥(CoverCell.side C false)) :
    (CoverCell.bipartiteBlock C G).degree (Sum.inl u) = ∑ v ∈ CoverCell.side C true, G.multiplicity u.val v := by
  rw [Multigraph.degree_eq_sum_multiplicity, Fintype.sum_sum_type]
  simp_rw [CoverCell.bipartiteBlock_multiplicity_left C G hdisj, CoverCell.bipartiteBlock_multiplicity_cross C G hdisj]
  rw [Finset.sum_const_zero, zero_add]
  exact (CoverCell.side C true).sum_coe_sort _

private theorem bipartite_degree_sum_right (G : Multigraph V E) (C : Finset (DoubleVertex V))
    (hdisj : Disjoint (CoverCell.side C false) (CoverCell.side C true)) (u : ↥(CoverCell.side C true)) :
    (CoverCell.bipartiteBlock C G).degree (Sum.inr u) = ∑ v ∈ CoverCell.side C false, G.multiplicity u.val v := by
  rw [Multigraph.degree_eq_sum_multiplicity, Fintype.sum_sum_type]
  simp_rw [CoverCell.bipartiteBlock_multiplicity_right C G hdisj,
    (CoverCell.bipartiteBlock C G).multiplicity_comm (Sum.inr u), CoverCell.bipartiteBlock_multiplicity_cross C G hdisj,
    G.multiplicity_comm _ u.val]
  rw [Finset.sum_const_zero, add_zero]
  exact (CoverCell.side C false).sum_coe_sort _

/-- Every block is dense even when all of its internal edges are retained. -/
theorem induced_block_degree_lower {S : Finset V} (hS : S ∈ P.blocks) (v : ↥S) :
    (q : ℝ) - μ * P.loss ≤ ((G.induce S).degree v : ℝ) := by
  let C := P.cellFor S
  have hproj : CoverCell.project C = S := P.projection S hS
  have hv : v.val ∈ CoverCell.project C := by rw [hproj]; exact v.property
  by_cases hfix : CoverCell.flipped C = C
  · have h := P.ordinary_degree S hS hfix ⟨v.val, hv⟩
    rw [induced_degree_sum] at h ⊢
    simpa only [P.projection S hS] using h
  · have hdisj := P.bipartite_disjoint S hS hfix
    have hunion : CoverCell.side C false ∪ CoverCell.side C true = S :=
      (CoverCell.project_eq_union_sides C).symm.trans hproj
    have hl : CoverCell.side C false ⊆ S := hunion ▸ Finset.subset_union_left
    have hr : CoverCell.side C true ⊆ S := hunion ▸ Finset.subset_union_right
    rw [CoverCell.project_eq_union_sides] at hv
    rcases Finset.mem_union.mp hv with hv | hv
    · have h := P.bipartite_degree S hS hfix (Sum.inl ⟨v.val, hv⟩)
      rw [bipartite_degree_sum_left G C hdisj] at h
      rw [induced_degree_sum]
      exact h.trans (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => Nat.zero_le _)))
    · have h := P.bipartite_degree S hS hfix (Sum.inr ⟨v.val, hv⟩)
      rw [bipartite_degree_sum_right G C hdisj] at h
      rw [induced_degree_sum]
      exact h.trans (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => Nat.zero_le _)))

end WeightedBlockDecomposition

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

structure ReserveApplication {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
    (P : RegularPartitionSchedule α boundaryMin η M) (R : Multigraph V E) (q μ : ℕ) where
  b : ℝ
  β : ℝ
  L : ℕ
  parameter : (b, L) ∈ P.firstTable
  β_pos : 0 < β
  β_le : β ≤ 1
  coefficient : b = β ^ (L - 1)
  length_odd : Odd L
  length_ge : 3 ≤ L
  partition : WeightedBlockDecomposition R q μ (11 / 2) (regularFirstError α P.ζ₁ η b L) b β L
  seed : Finset V
  seed_mem : seed ∈ partition.blocks
  size_upper : (R.order : ℝ) ≤ 6 * ((q : ℝ) / μ)
  scale_lower : (q : ℝ) / μ / 2 ≤ (partition.blockScale seed : ℝ)
  outside_degree : ∀ v ∈ seed, ((R.withoutInside seed).degree v : ℝ) ≤ μ * partition.loss
  seed_boundary : ∀ v ∈ seed, ((R.withoutInside seed).degree v : ℝ) ≤ α * q
  seed_palette_order : M b L ≤ partition.blockScale seed
  seed_palette_omissions : 6 * partition.loss + 4 ≤ η b L * (partition.blockScale seed : ℝ)

set_option maxHeartbeats 500000 in
/-- The first block lemma application supplies a genuine reserved seed. -/
theorem exists_reserveApplication {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
    (P : RegularPartitionSchedule α boundaryMin η M) (R : Multigraph V E) (q μ : ℕ)
    (hα : 0 < α) (hη : ∀ b L, 0 < η b L) (hμ : 0 < μ) (hn : 0 < R.order)
    (hreg : R.Regular q) (hcap : R.maxMultiplicity ≤ μ)
    (hD : (P.cutoff : ℝ) ≤ (q : ℝ) / μ) (hN : (R.order : ℝ) ≤ 5 * ((q : ℝ) / μ) + 19 / 4) :
    Nonempty (ReserveApplication P R q μ) := by
  let D := (q : ℝ) / μ
  let N := (R.order : ℝ)
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
  have h64 : (64 : ℝ) ≤ D := (Nat.cast_le.mpr P.cutoff_ge).trans hD
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
  have hDle : D ≤ N := by
    have hc := R.sum_multiplicity_le_of_mem hcap (Finset.mem_univ v)
    rw [← R.degree_eq_sum_multiplicity, hreg v, Finset.card_univ] at hc
    have hmul : q ≤ μ * R.order := hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    apply (div_le_iff₀ hμ').mpr
    have : (q : ℝ) ≤ (μ : ℝ) * N := by dsimp [N]; exact_mod_cast hmul
    simpa only [mul_comm] using this
  have hlow : N / (11 / 2) ≤ D := by linarith only [hN, h64]
  have hhigh : D ≤ 2 * N := by linarith only [hDle, hNpos]
  have hN6 : N ≤ 6 * D := by linarith only [hN, h64]
  have hdegree : R.maxDegree ≤ q := (R.maxDegree_le_iff _).mpr (fun v => (hreg v).le)
  have hzero : (∑ v : V, ((q : ℝ) - R.degree v)) ≤ P.ζ₀ * μ * N ^ 2 := by
    rw [Finset.sum_eq_zero (fun v _ => by rw [hreg v, sub_self])]
    have := P.positive₀
    positivity
  obtain ⟨b, β, L, hparam, hβ, hβ', hcoef, hodd, hL, ⟨A⟩⟩ := P.first R q μ hμ hdegree hcap hlow hhigh hzero
  have hEps := regularFirstError_le α P.ζ₁ η b L
  have hLoss : A.loss ≤ N / 1000 := by
    have hh := mul_le_mul_of_nonneg_right hEps.1 hNpos.le
    linarith only [A.loss_small, hh]
  have hU : A.exceptional ≠ Finset.univ := by
    intro he
    have he' := A.exceptional_size
    rw [he, Finset.card_univ] at he'
    change N ≤ A.loss at he'
    linarith only [hLoss, he', hNpos]
  obtain ⟨x, _, hx⟩ := Finset.not_subset.mp (fun h => hU (Finset.Subset.antisymm (Finset.subset_univ _) h))
  obtain ⟨S, hS, _⟩ := (A.partition x).mp hx
  have hScale : D / 2 ≤ (A.blockScale S : ℝ) := by
    linarith only [A.blockScale_lower hS, hLoss, hN6, h64]
  have hout (v : V) (hv : v ∈ S) : ((R.withoutInside S).degree v : ℝ) ≤ μ * A.loss := by
    have hsum := R.induce_degree_add_withoutInside S ⟨v, hv⟩
    rw [hreg v] at hsum
    have hsum' : ((R.induce S).degree ⟨v, hv⟩ : ℝ) + ((R.withoutInside S).degree v : ℝ) = q :=
      by exact_mod_cast hsum
    linarith only [hsum', A.induced_block_degree_lower hS ⟨v, hv⟩]
  have hBd : (μ : ℝ) * A.loss ≤ α * q := by
    have hLossα : A.loss ≤ α * D := by
      have h₁ : A.loss ≤ (α / 100) * N := A.loss_small.trans (mul_le_mul_of_nonneg_right hEps.2.2.1 hNpos.le)
      have h₂ := mul_le_mul_of_nonneg_left hN6 (show 0 ≤ α / 100 by positivity)
      have h₃ : 0 ≤ α * D := mul_nonneg hα.le (by linarith)
      nlinarith only [h₁, h₂, h₃]
    exact (mul_le_mul_of_nonneg_left hLossα hμ'.le).trans_eq (by dsimp [D]; field_simp)
  have hM : M b L ≤ A.blockScale S := by
    have hOrder : (2 : ℝ) * (M b L : ℝ) ≤ D := by
      have hm : (2 : ℝ) * (M b L : ℝ) ≤ (P.cutoff : ℝ) := by exact_mod_cast P.first_order_ge b L hparam
      exact hm.trans hD
    exact_mod_cast (show (M b L : ℝ) ≤ (A.blockScale S : ℝ) by linarith only [hOrder, hScale])
  have hOmission : 6 * A.loss + 4 ≤ η b L * (A.blockScale S : ℝ) := by
    have hη' := hη b L
    have h₁ : A.loss ≤ (η b L / 144) * N := A.loss_small.trans (mul_le_mul_of_nonneg_right hEps.2.2.2 hNpos.le)
    have h₂ := mul_le_mul_of_nonneg_left hN6 hη'.le
    have h₃ := mul_le_mul_of_nonneg_left hScale hη'.le
    have h₄ : (16 : ℝ) ≤ D * η b L :=
      (div_le_iff₀ hη').mp ((P.first_additive_ge b L hparam).trans hD)
    nlinarith only [h₁, h₂, h₃, h₄]
  exact ⟨⟨b, β, L, hparam, hβ, hβ', hcoef, hodd, hL, A, S, hS, hN6, hScale, hout,
    fun v hv => (hout v hv).trans hBd, hM, hOmission⟩⟩

/-- The actual multigraph induced by the first failing prefix outside the seed. -/
abbrev outsidePrefix (R : Multigraph V E) {S : Finset V} {q : ℕ}
    (F : CriticalPrefix (R.withoutInside S) q) := ((R.withoutInside S).onEdges F.copies).induce Sᶜ

private theorem critical_outside_deficit_real (R : Multigraph V E) {S : Finset V} {q μ : ℕ} {h : ℝ}
    (F : CriticalPrefix (R.withoutInside S) q) (hreg : R.Regular q)
    (hh : 0 ≤ h) (hout : ∀ v ∈ S, ((R.withoutInside S).degree v : ℝ) ≤ μ * h) :
    (∑ v : ↥Sᶜ, ((q : ℝ) - (outsidePrefix R F).degree v)) ≤
      (Sᶜ.card : ℝ) + (μ : ℝ) * (S.card : ℝ) * h := by
  let c := ⌊(μ : ℝ) * h⌋₊
  let H := outsidePrefix R F
  let G := (R.withoutInside S).onEdges F.copies
  have hfloor : (c : ℝ) ≤ (μ : ℝ) * h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg μ) hh)
  have hdegR : R.maxDegree ≤ q := (R.maxDegree_le_iff _).mpr (fun v => (hreg v).le)
  have hdegG : G.maxDegree ≤ q :=
    (((R.withoutInside S).onEdges_maxDegree_le F.copies).trans (R.onEdges_maxDegree_le _)).trans hdegR
  have hdeg (v : ↥Sᶜ) : H.degree v ≤ q := ((H.degree_le_maxDegree v).trans (G.induce_maxDegree_le Sᶜ)).trans hdegG
  have hN := R.critical_outside_deficit S F.copies hreg F.degree_loss (fun v hv => Nat.le_floor (hout v hv))
  have hnat : (∑ v : ↥Sᶜ, (q - H.degree v : ℕ)) ≤ Sᶜ.card + S.card * c := by
    change (∑ v ∈ Sᶜ, (q - (G.incidentEdges v ∩ G.insideEdges Sᶜ).card)) ≤ _ at hN
    simp_rw [show ∀ v : ↥Sᶜ, H.degree v = (G.incidentEdges v.val ∩ G.insideEdges Sᶜ).card from G.induce_degree Sᶜ]
    exact ((Sᶜ).sum_coe_sort (fun v => q - (G.incidentEdges v ∩ G.insideEdges Sᶜ).card)).trans_le hN
  have hcast : ((∑ v : ↥Sᶜ, (q - H.degree v : ℕ)) : ℝ) ≤ (Sᶜ.card : ℝ) + S.card * c := by
    exact_mod_cast hnat
  simp_rw [Nat.cast_sub (hdeg _)] at hcast
  have hprod := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)
  change (∑ v : ↥Sᶜ, ((q : ℝ) - H.degree v)) ≤ _
  nlinarith only [hcast, hprod]

structure OutsideApplication {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
    {P : RegularPartitionSchedule α boundaryMin η M} {R : Multigraph V E} {q μ : ℕ}
    (A : ReserveApplication P R q μ) (F : CriticalPrefix (R.withoutInside A.seed) q) where
  b : ℝ
  β : ℝ
  L : ℕ
  parameter : (b, L) ∈ P.secondTable
  β_pos : 0 < β
  β_le : β ≤ 1
  coefficient : b = β ^ (L - 1)
  length_odd : Odd L
  length_ge : 3 ≤ L
  partition : WeightedBlockDecomposition (outsidePrefix R F) q μ (41 / 10) (regularSecondError α η b L) b β L
  blocks_le_four : partition.blocks.card ≤ 4
  size_upper : (A.seedᶜ.card : ℝ) ≤ (41 / 10) * ((q : ℝ) / μ)
  exceptional_small : (partition.exceptional.card : ℝ) ≤ α * ((q : ℝ) / μ)
  loss_degree : (μ : ℝ) * partition.loss ≤ α * q
  dense_blocks : ∀ S ∈ partition.blocks, ∀ v : ↥S,
    (1 - α) * (q : ℝ) ≤ (((outsidePrefix R F).induce S).degree v : ℝ)
  scale_ge : ∀ S ∈ partition.blocks, (A.seedᶜ.card : ℝ) / 5 ≤ (partition.blockScale S : ℝ)
  palette_order : ∀ S ∈ partition.blocks, M b L ≤ partition.blockScale S
  palette_omissions : ∀ S ∈ partition.blocks, 12 * partition.loss + 10 ≤ η b L * (partition.blockScale S : ℝ)

set_option maxHeartbeats 800000 in
/-- The second invocation of Appendix A.1 on the actual exterior prefix. -/
theorem exists_outsideApplication {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
    {P : RegularPartitionSchedule α boundaryMin η M} {R : Multigraph V E} {q μ : ℕ}
    (A : ReserveApplication P R q μ) (F : CriticalPrefix (R.withoutInside A.seed) q)
    (hα : 0 < α) (hη : ∀ b L, 0 < η b L) (hμ : 0 < μ)
    (hreg : R.Regular q) (hcap : R.maxMultiplicity ≤ μ)
    (hD : (P.cutoff : ℝ) ≤ (q : ℝ) / μ) (hN : (R.order : ℝ) ≤ 5 * ((q : ℝ) / μ) + 19 / 4)
    (hlarge : q ≤ 2 * μ * A.seedᶜ.card) : Nonempty (OutsideApplication A F) := by
  let D := (q : ℝ) / μ
  let N := (R.order : ℝ)
  let m := (A.seedᶜ.card : ℝ)
  let s := (A.seed.card : ℝ)
  let H := outsidePrefix R F
  let G := (R.withoutInside A.seed).onEdges F.copies
  have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
  have hμ₁ : 1 ≤ (μ : ℝ) := by exact_mod_cast hμ
  have h64 : (64 : ℝ) ≤ D := (Nat.cast_le.mpr P.cutoff_ge).trans hD
  have hD2 : D ≤ 2 * m := by
    apply (div_le_iff₀ hμ').mpr
    have h : (q : ℝ) ≤ 2 * (μ : ℝ) * m := by dsimp [m]; exact_mod_cast hlarge
    nlinarith only [h]
  have hmpos : 0 < m := by linarith only [h64, hD2]
  have hN₀ : 0 ≤ N := Nat.cast_nonneg R.order
  have hs₀ : 0 ≤ s := Nat.cast_nonneg A.seed.card
  have hsum : m + s = N := by
    dsimp [m, s, N, Multigraph.order]
    exact_mod_cast (Finset.card_add_card_compl A.seed).symm.trans (add_comm _ _) |> Eq.symm
  have hN12 : N ≤ 12 * m := by linarith only [A.size_upper, hD2]
  have hEps₀ := regularFirstError_le α P.ζ₁ η A.b A.L
  have hLoss₀ : A.partition.loss ≤ N / 1000 := by
    have hp := mul_le_mul_of_nonneg_right hEps₀.1 hN₀
    linarith only [A.partition.loss_small, hp]
  have hLossζ : A.partition.loss ≤ (P.ζ₁ / 288) * N :=
    A.partition.loss_small.trans (mul_le_mul_of_nonneg_right hEps₀.2.1 hN₀)
  have hmUpper : m ≤ (41 / 10) * D := by
    linarith only [hsum, hN, A.partition.block_card_lower A.seed_mem, hLoss₀, A.size_upper, h64]
  have hdeg : H.maxDegree ≤ q :=
    ((G.induce_maxDegree_le _).trans (((R.withoutInside A.seed).onEdges_maxDegree_le _).trans
      (R.onEdges_maxDegree_le _))).trans ((R.maxDegree_le_iff _).mpr (fun v => (hreg v).le))
  have hmult : H.maxMultiplicity ≤ μ :=
    ((G.induce_maxMultiplicity_le _).trans (((R.withoutInside A.seed).onEdges_maxMultiplicity_le _).trans
      (R.onEdges_maxMultiplicity_le _))).trans hcap
  have hOrd : (H.order : ℝ) = m := by dsimp [H, outsidePrefix, m]; rw [Multigraph.induce_order]
  have hDef : (∑ v : ↥A.seedᶜ, ((q : ℝ) - H.degree v)) ≤ P.ζ₁ * μ * m ^ 2 := by
    have hCut := critical_outside_deficit_real R F hreg A.partition.loss_nonneg A.outside_degree
    have hsN : s ≤ N := by linarith only [hsum, hmpos]
    have hζ := P.positive₁
    have hfirst : (μ : ℝ) * s * A.partition.loss ≤ P.ζ₁ * μ * m ^ 2 / 2 := by
      have hSL : s * A.partition.loss ≤ N * ((P.ζ₁ / 288) * N) :=
        mul_le_mul hsN hLossζ A.partition.loss_nonneg hN₀
      have hNsq := pow_le_pow_left₀ hN₀ hN12 2
      have hNs := mul_le_mul_of_nonneg_left hNsq (show 0 ≤ P.ζ₁ * ((μ : ℝ)) / 288 by positivity)
      have hμSL := mul_le_mul_of_nonneg_left hSL hμ'.le
      nlinarith only [hNs, hμSL]
    have hsecond : m ≤ P.ζ₁ * μ * m ^ 2 / 2 := by
      have hc : (4 : ℝ) ≤ D * P.ζ₁ := (div_le_iff₀ hζ).mp (P.deficit_ge.trans hD)
      have hmul := mul_le_mul_of_nonneg_right hD2 hζ.le
      have hζm : (2 : ℝ) ≤ P.ζ₁ * m := by nlinarith only [hc, hmul]
      have hζμ := mul_le_mul_of_nonneg_left hμ₁ (show 0 ≤ P.ζ₁ * m ^ 2 by positivity)
      have hzmm := mul_le_mul_of_nonneg_right hζm hmpos.le
      nlinarith only [hζμ, hzmm]
    nlinarith only [hCut, hfirst, hsecond]
  obtain ⟨b, β, L, hparam, hβ, hβ', hcoef, hodd, hL, ⟨B⟩⟩ := P.second H q μ hμ hdeg hmult
    (by rw [hOrd]; linarith only [hmUpper]) (by rw [hOrd]; exact hD2) (by rw [hOrd]; exact hDef)
  have hEps₁ := regularSecondError_le α η b L
  have hLoss₁ : B.loss ≤ m / 1000 := by
    have hp := mul_le_mul_of_nonneg_right hEps₁.1 hmpos.le
    have hsmall := B.loss_small
    rw [hOrd] at hsmall
    linarith only [hsmall, hp]
  have hLossα : B.loss ≤ α * D := by
    have ha : B.loss ≤ (α / 5) * m := by
      rw [← hOrd]
      exact B.loss_small.trans (mul_le_mul_of_nonneg_right hEps₁.2.1 (Nat.cast_nonneg _))
    have hm5 : m ≤ 5 * D := by linarith only [hmUpper, h64]
    exact ha.trans ((mul_le_mul_of_nonneg_left hm5 (show 0 ≤ α / 5 by positivity)).trans_eq (by ring))
  have hScaledLoss : (μ : ℝ) * B.loss ≤ α * q :=
    (mul_le_mul_of_nonneg_left hLossα hμ'.le).trans_eq (by dsimp [D]; field_simp)
  have hscale (S : Finset ↥A.seedᶜ) (hS : S ∈ B.blocks) : m / 5 ≤ (B.blockScale S : ℝ) := by
    linarith only [B.blockScale_lower hS, hLoss₁, hmUpper, hmpos]
  refine ⟨{
    b := b, β := β, L := L, parameter := hparam, β_pos := hβ, β_le := hβ', coefficient := hcoef
    length_odd := hodd, length_ge := hL, partition := B, blocks_le_four := ?_
    size_upper := hmUpper, exceptional_small := B.exceptional_size.trans hLossα, loss_degree := hScaledLoss
    dense_blocks := ?_, scale_ge := hscale, palette_order := ?_, palette_omissions := ?_
  }⟩
  · have h := B.blocks_card_le_side_count.trans B.side_count
    have hfloor : ⌊(41 / 10 : ℝ)⌋₊ = 4 := by
      apply (Nat.floor_eq_iff' (by decide)).mpr
      norm_num
    exact h.trans_eq hfloor
  · intro S hS v
    nlinarith only [B.induced_block_degree_lower hS v, hScaledLoss]
  · intro S hS
    have hM : (10 : ℝ) * (M b L : ℝ) ≤ (P.cutoff : ℝ) := by exact_mod_cast P.second_order_ge b L hparam
    exact_mod_cast (show (M b L : ℝ) ≤ (B.blockScale S : ℝ) by linarith only [hM, hD, hD2, hscale S hS])
  · intro S hS
    have hη' := hη b L
    have hsmall : B.loss ≤ (η b L / 120) * m := by
      rw [← hOrd]
      exact B.loss_small.trans (mul_le_mul_of_nonneg_right hEps₁.2.2 (Nat.cast_nonneg _))
    have hηscale := mul_le_mul_of_nonneg_left (hscale S hS) hη'.le
    have hηD := mul_le_mul_of_nonneg_left hD2 hη'.le
    have hc : (200 : ℝ) ≤ D * η b L := (div_le_iff₀ hη').mp ((P.second_additive_ge b L hparam).trans hD)
    nlinarith only [hsmall, hηscale, hηD, hc]

end Stiebitz
