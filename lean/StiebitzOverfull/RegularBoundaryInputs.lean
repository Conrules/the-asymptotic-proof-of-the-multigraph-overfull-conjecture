import StiebitzOverfull.RegularPartition
import StiebitzOverfull.SmallPrefix

/-!
# The actual inputs to the ambient boundary lemma in §3

The small branch has only exceptional outside vertices. In the large branch,
the actual exterior blocks give a finite family of ambient labels.
-/

namespace Stiebitz

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}

namespace ReserveApplication

variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} (A : ReserveApplication P R q μ)

theorem seed_card_ge : (q : ℝ) / μ / 2 ≤ (A.seed.card : ℝ) :=
  A.scale_lower.trans (Nat.cast_le.mpr (A.partition.blockScale_le_card A.seed_mem))

theorem small_exceptional_bound (hα : 0 < α) (hμ : 0 < μ) (hreg : R.Regular q)
    (hcap : R.maxMultiplicity ≤ μ) (hsmall : 2 * μ * A.seedᶜ.card < q) :
    (A.seedᶜ.card : ℝ) ≤ α * ((q : ℝ) / μ) := by
  have h := R.regular_small_complement_real A.seed hμ hreg hcap A.size_upper hsmall
    A.partition.loss_nonneg A.outside_degree
  have ha := (regularFirstError_le α P.ζ₁ η A.b A.L).2.2.1
  have hloss : A.partition.loss ≤ (α / 100) * (R.order : ℝ) :=
    A.partition.loss_small.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  have hscaled := mul_le_mul_of_nonneg_left A.size_upper (show 0 ≤ α / 100 by positivity)
  have hnonneg : 0 ≤ α * ((q : ℝ) / μ) := by positivity
  nlinarith only [h, hloss, hscaled, hnonneg]

/-- Apply the ambient boundary theorem to the actual small outside prefix. -/
theorem small_colourable_of_ambient (ambient : BoundaryAmbientTheorem)
    (F : CriticalPrefix (R.withoutInside A.seed) q)
    (hα : 0 < α) (hα' : α = (boundaryTolerance : ℝ)) (hμ : 0 < μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ) (heven : Even R.order) (hreg : R.Regular q)
    (hcap : R.OddCapacity q) (hmult : R.maxMultiplicity ≤ μ)
    (hN : (R.order : ℚ) ≤ 5 * ((q : ℚ) / μ) + 19 / 4) (hsmall : 2 * μ * A.seedᶜ.card < q) :
    ((R.withoutInside A.seed).onEdges F.copies).EdgeColorable q := by
  have hseed : ((q : ℚ) / μ) / 2 ≤ (A.seed.card : ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact A.seed_card_ge
  have hU : (A.seedᶜ.card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    rw [← hα']
    exact A.small_exceptional_bound hα hμ hreg hmult hsmall
  have hout (v : V) (hv : v ∈ A.seed) :
      (((R.withoutInside A.seed).onEdges F.copies).degree v : ℚ) ≤ boundaryTolerance * q := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    rw [← hα']
    exact (Nat.cast_le.mpr ((R.withoutInside A.seed).onEdges_degree_le F.copies v)).trans (A.seed_boundary v hv)
  exact smallPrefix_colourable_of_ambient ambient R q μ A.seed F hμ hD heven hreg hmult hN hseed hcap hU hout

end ReserveApplication

namespace WeightedBlockDecomposition

variable {G : Multigraph V E} {q μ : ℕ} {K ε b β : ℝ} {L : ℕ}
variable (B : WeightedBlockDecomposition G q μ K ε b β L)

noncomputable def blockIndex : ↥B.blocks ≃ Fin B.blocks.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)

/-- The unique block index of a nonexceptional vertex. -/
noncomputable def indexOf (v : V) : Option (Fin B.blocks.card) := by
  classical
  exact if h : ∃ S ∈ B.blocks, v ∈ S then
    some (B.blockIndex ⟨Classical.choose h, (Classical.choose_spec h).1⟩) else none

omit [DecidableEq E] in
theorem indexOf_eq_some_iff (v : V) (i : Fin B.blocks.card) :
    B.indexOf v = some i ↔ v ∈ (B.blockIndex.symm i).val := by
  classical
  unfold indexOf
  by_cases h : ∃ S ∈ B.blocks, v ∈ S
  · rw [dif_pos h]
    let S : ↥B.blocks := ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    have hvS : v ∈ S.val := (Classical.choose_spec h).2
    change some (B.blockIndex S) = some i ↔ _
    constructor
    · intro he
      rw [← Option.some.inj he, Equiv.symm_apply_apply]
      exact hvS
    · intro hv
      have he : S.val = (B.blockIndex.symm i).val := by
        by_contra hne
        exact Finset.disjoint_left.mp (B.disjoint_blocks _ S.property _ (B.blockIndex.symm i).property hne) hvS hv
      rw [show S = B.blockIndex.symm i from Subtype.ext he, Equiv.apply_symm_apply]
  · rw [dif_neg h]
    constructor
    · intro he
      cases he
    · intro hv
      exact (h ⟨_, (B.blockIndex.symm i).property, hv⟩).elim

omit [DecidableEq E] in
theorem indexOf_eq_none_iff (v : V) : B.indexOf v = none ↔ v ∈ B.exceptional := by
  classical
  by_cases h : ∃ S ∈ B.blocks, v ∈ S
  · have hv := (B.partition v).mpr h
    simp [indexOf, h, hv]
  · have hv : v ∈ B.exceptional := by
      by_contra hne
      exact h ((B.partition v).mp hne)
    simp [indexOf, h, hv]

end WeightedBlockDecomposition

/-- A vertex shore on the exterior subtype, regarded as a shore of the ambient graph. -/
def liftExterior (S : Finset V) (B : Finset ↥Sᶜ) : Finset V :=
  B.map (Function.Embedding.subtype _)

omit [Fintype E] [DecidableEq E] in
theorem mem_liftExterior_iff {S : Finset V} {B : Finset ↥Sᶜ} {v : V} :
    v ∈ liftExterior S B ↔ ∃ h : v ∈ Sᶜ, (⟨v, h⟩ : ↥Sᶜ) ∈ B := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨u.property, hu⟩
  · rintro ⟨h, hv⟩
    exact Finset.mem_map.mpr ⟨⟨v, h⟩, hv, rfl⟩

namespace OutsideApplication

variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} {A : ReserveApplication P R q μ}
variable {F : CriticalPrefix (R.withoutInside A.seed) q} (B : OutsideApplication A F)

/-- Seed vertices and exceptional exterior vertices are unlabelled. -/
noncomputable def labels (v : V) : Option (Fin B.partition.blocks.card) :=
  if hv : v ∈ A.seedᶜ then B.partition.indexOf ⟨v, hv⟩ else none

theorem labels_seed (v : V) (hv : v ∈ A.seed) : B.labels v = none :=
  dif_neg (by simpa using hv)

theorem labelledBlock_eq_lift (i : Fin B.partition.blocks.card) :
    labelledBlock B.labels i = liftExterior A.seed (B.partition.blockIndex.symm i).val := by
  ext v
  change v ∈ Finset.univ.filter (fun a => B.labels a = some i) ↔ _
  rw [Finset.mem_filter, mem_liftExterior_iff]
  simp only [Finset.mem_univ, true_and]
  by_cases hv : v ∈ A.seedᶜ
  · rw [labels, dif_pos hv, B.partition.indexOf_eq_some_iff]
    exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
  · rw [labels, dif_neg hv]
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      exact (hv h).elim

theorem exceptionalVertices_eq_lift : exceptionalVertices A.seedᶜ B.labels =
    liftExterior A.seed B.partition.exceptional := by
  ext v
  change v ∈ A.seedᶜ.filter (fun a => B.labels a = none) ↔ _
  rw [Finset.mem_filter, mem_liftExterior_iff]
  by_cases hv : v ∈ A.seedᶜ
  · rw [labels, dif_pos hv, B.partition.indexOf_eq_none_iff]
    exact ⟨fun h => ⟨hv, h.2⟩, fun ⟨_, h⟩ => ⟨hv, h⟩⟩
  · exact ⟨fun h => (hv h.1).elim, fun ⟨h, _⟩ => (hv h).elim⟩

theorem exceptionalVertices_card : (exceptionalVertices A.seedᶜ B.labels).card = B.partition.exceptional.card := by
  rw [B.exceptionalVertices_eq_lift, liftExterior, Finset.card_map]

private theorem induced_lift_degree (G : Multigraph V E) (S : Finset V) (U : Finset ↥Sᶜ)
    (u : ↥U) :
    (G.induce (liftExterior S U)).degree ⟨u.val.val, mem_liftExterior_iff.mpr ⟨u.val.property, u.property⟩⟩ =
      ((G.induce Sᶜ).induce U).degree u := by
  rw [WeightedBlockDecomposition.induced_degree_sum, WeightedBlockDecomposition.induced_degree_sum]
  simp_rw [G.induce_multiplicity]
  rw [liftExterior, Finset.sum_map]
  rfl

/-- The large branch's concrete flat graph, retaining exactly the ambient edge copies. -/
abbrev flatGraph : Multigraph V ↥(Multigraph.flatCopies (R.insideEdges A.seed)ᶜ F.copies) :=
  R.onEdges (Multigraph.flatCopies (R.insideEdges A.seed)ᶜ F.copies)

theorem labelled_dense (hα' : α = (boundaryTolerance : ℝ)) :
    (flatGraph (F := F)).BoundaryBlocksDense q B.labels := by
  let Q := (R.insideEdges A.seed)ᶜ
  let X := flatGraph (F := F)
  let G := (R.withoutInside A.seed).onEdges F.copies
  have hEq (u v : V) : X.multiplicity u v = G.multiplicity u v := by
    unfold X flatGraph
    rw [R.flatGraph_eq_relabel]
    exact G.relabel_multiplicity (Equiv.refl V) (Multigraph.flatCopyEquiv Q F.copies) u v
  intro i v hv
  let U := B.partition.blockIndex.symm i
  rw [B.labelledBlock_eq_lift i] at hv
  obtain ⟨hv₀, hvU⟩ := mem_liftExterior_iff.mp hv
  have hvS : v ∈ liftExterior A.seed U.val := mem_liftExterior_iff.mpr ⟨hv₀, hvU⟩
  have heq : ((X.onEdges (X.insideEdges (liftExterior A.seed U.val))).degree v) =
      (((outsidePrefix R F).induce U.val).degree ⟨⟨v, hv₀⟩, hvU⟩) := by
    rw [X.onEdges_degree, ← X.induce_degree (liftExterior A.seed U.val) ⟨v, hvS⟩,
      WeightedBlockDecomposition.induced_degree_sum]
    simp_rw [hEq]
    rw [← WeightedBlockDecomposition.induced_degree_sum G (liftExterior A.seed U.val) ⟨v, hvS⟩]
    exact induced_lift_degree G A.seed U.val ⟨⟨v, hv₀⟩, hvU⟩
  rw [B.labelledBlock_eq_lift i, heq]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  rw [← hα']
  exact B.dense_blocks U.val U.property ⟨⟨v, hv₀⟩, hvU⟩

/-- Apply Appendix B to the labelled exterior partition of the actual prefix. -/
theorem boundaryColourable_of_ambient (ambient : BoundaryAmbientTheorem)
    (hα' : α = (boundaryTolerance : ℝ)) (hμ : 0 < μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ) (heven : Even R.order) (hreg : R.Regular q)
    (hcap : R.OddCapacity q) (hmult : R.maxMultiplicity ≤ μ)
    (hN : (R.order : ℚ) ≤ 5 * ((q : ℚ) / μ) + 19 / 4) :
    (flatGraph (F := F)).BoundaryColourable q A.seedᶜ B.labels ∅ := by
  let Q := (R.insideEdges A.seed)ᶜ
  let copies := Multigraph.flatCopies Q F.copies
  let X := R.onEdges copies
  have hseed : ((q : ℚ) / μ) / 2 ≤ (A.seed.card : ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact A.seed_card_ge
  have hord : Disjoint copies (R.insideEdges A.seed) :=
    disjoint_compl_left.mono_left (Multigraph.flatCopies_subset Q F.copies)
  have hdel : ∃ e : ↥copies, (X.onEdges (Finset.univ.erase e)).EdgeColorable q :=
    ⟨Multigraph.flatCopyEquiv Q F.copies ⟨F.last, F.last_mem⟩,
      (R.flatEraseEmbedding ⟨F.last, F.last_mem⟩).edgeColorable F.without_last⟩
  have hdeg (v : V) (hv : v ∈ A.seed) : (X.degree v : ℚ) ≤ boundaryTolerance * q ∧ B.labels v = none := by
    refine ⟨?_, B.labels_seed v hv⟩
    have hEq : X.degree v = ((R.withoutInside A.seed).onEdges F.copies).degree v := by
      unfold X copies
      rw [R.flatGraph_eq_relabel]
      exact ((R.withoutInside A.seed).onEdges F.copies).relabel_degree (Equiv.refl V)
        (Multigraph.flatCopyEquiv Q F.copies) v
    rw [hEq]
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    rw [← hα']
    exact (Nat.cast_le.mpr ((R.withoutInside A.seed).onEdges_degree_le F.copies v)).trans (A.seed_boundary v hv)
  have hU : ((exceptionalVertices A.seedᶜ B.labels).card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ) := by
    rw [B.exceptionalVertices_card]
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    rw [← hα']
    exact B.exceptional_small
  exact ambient V E R q μ A.seed copies B.partition.blocks.card B.labels hμ hD heven hreg hmult hN
    hseed hord (R.onEdges_oddCapacity copies hcap) hdel hdeg B.blocks_le_four hU (B.labelled_dense hα')

end OutsideApplication

end Stiebitz
