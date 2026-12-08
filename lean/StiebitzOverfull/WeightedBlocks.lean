import StiebitzOverfull.WeightedProjection
import StiebitzOverfull.WeightedSurvival
import StiebitzOverfull.WeightedLadder

/-!
# The weighted block lemma, Appendix A.1

The block data refer to actual induced or bipartite subgraphs of the original
multigraph. A projected block is represented by one cell of its double-cover
orbit; this also records its ordinary or bipartite geometry.
-/

namespace Stiebitz

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The number of block sides represented by one cover cell. -/
def CoverCell.sideCount (C : Finset (DoubleVertex V)) : ℕ := if CoverCell.flipped C = C then 1 else 2

/-- The data and guarantees of weighted block decomposition on the original graph. -/
structure WeightedBlockDecomposition (G : Multigraph V E) (q μ : ℕ) (K ε b β : ℝ) (L : ℕ) where
  loss : ℝ
  loss_nonneg : 0 ≤ loss
  loss_small : loss ≤ ε * (G.order : ℝ)
  exceptional : Finset V
  exceptional_size : (exceptional.card : ℝ) ≤ loss
  blocks : Finset (Finset V)
  cellFor : Finset V → Finset (DoubleVertex V)
  projection : ∀ S ∈ blocks, CoverCell.project (cellFor S) = S
  nonempty_block : ∀ S ∈ blocks, S.Nonempty
  disjoint_blocks : ∀ S ∈ blocks, ∀ T ∈ blocks, S ≠ T → Disjoint S T
  partition : ∀ v, v ∉ exceptional ↔ ∃ S ∈ blocks, v ∈ S
  side_count : ∑ S ∈ blocks, CoverCell.sideCount (cellFor S) ≤ ⌊K⌋₊
  side_count_three : (G.order : ℝ) / 3 < (q : ℝ) / μ →
    ∑ S ∈ blocks, CoverCell.sideCount (cellFor S) ≤ 3
  ordinary_size : ∀ S ∈ blocks, CoverCell.flipped (cellFor S) = cellFor S →
    (q : ℝ) / μ - loss ≤ (S.card : ℝ)
  ordinary_degree : ∀ S ∈ blocks, CoverCell.flipped (cellFor S) = cellFor S →
    ∀ u : ↥(CoverCell.project (cellFor S)), (q : ℝ) - μ * loss ≤ ((G.induce (CoverCell.project (cellFor S))).degree u : ℝ)
  ordinary_walks : ∀ S ∈ blocks, CoverCell.flipped (cellFor S) = cellFor S →
    ∀ u v : ↥(CoverCell.project (cellFor S)), b * (G.order : ℝ) ^ (L - 1) ≤
      (walkCount ((G.induce (CoverCell.project (cellFor S))).heavyAdj β μ) u L v : ℝ)
  bipartite_disjoint : ∀ S ∈ blocks, CoverCell.flipped (cellFor S) ≠ cellFor S →
    Disjoint (CoverCell.side (cellFor S) false) (CoverCell.side (cellFor S) true)
  bipartite_size : ∀ S ∈ blocks, CoverCell.flipped (cellFor S) ≠ cellFor S → ∀ tag,
    (q : ℝ) / μ - loss ≤ ((CoverCell.side (cellFor S) tag).card : ℝ)
  bipartite_degree : ∀ S ∈ blocks, CoverCell.flipped (cellFor S) ≠ cellFor S →
    ∀ u : ↥(CoverCell.side (cellFor S) false) ⊕ ↥(CoverCell.side (cellFor S) true),
      (q : ℝ) - μ * loss ≤ ((CoverCell.bipartiteBlock (cellFor S) G).degree u : ℝ)
  bipartite_walks : ∀ S ∈ blocks, CoverCell.flipped (cellFor S) ≠ cellFor S →
    ∀ (u : ↥(CoverCell.side (cellFor S) false)) (v : ↥(CoverCell.side (cellFor S) true)),
      b * (G.order : ℝ) ^ (L - 1) ≤
        (walkCount ((CoverCell.bipartiteBlock (cellFor S) G).heavyAdj β μ) (Sum.inl u) L (Sum.inr v) : ℝ)

/-- Use a fixed parameter table and a fixed total-deficit tolerance. -/
def WeightedBlockApplication (K ζ : ℝ) (ε : ℝ → ℕ → ℝ) (table : Finset (ℝ × ℕ)) : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E) (q μ : ℕ),
    0 < μ → G.maxDegree ≤ q → G.maxMultiplicity ≤ μ →
    (G.order : ℝ) / K ≤ (q : ℝ) / μ → (q : ℝ) / μ ≤ 2 * (G.order : ℝ) →
    (∑ v : V, ((q : ℝ) - G.degree v)) ≤ ζ * μ * (G.order : ℝ) ^ 2 →
    ∃ (b β : ℝ) (L : ℕ), (b, L) ∈ table ∧ 0 < β ∧ β ≤ 1 ∧
      b = β ^ (L - 1) ∧ Odd L ∧ 3 ≤ L ∧ Nonempty (WeightedBlockDecomposition G q μ K (ε b L) b β L)

/-- The parameter list and the deficiency tolerance are uniform in `n` and `μ`. -/
def WeightedBlockTheorem : Prop :=
  ∀ (K : ℝ), 1 < K → K < 6 → ∀ ε : ℝ → ℕ → ℝ,
  (∀ b L, 0 < b → b ≤ 1 → Odd L → 3 ≤ L → 0 < ε b L ∧ ε b L < 1) →
  ∃ ζ : ℝ, 0 < ζ ∧ ∃ table, WeightedBlockApplication K ζ ε table

namespace CoverCell

variable (f : DoubleVertex V → ℕ) (removed : Finset (DoubleVertex V))

/-- The nonempty cover cells after removal, counted without duplicate labels. -/
def keptCells : Finset (Finset (DoubleVertex V)) :=
  ((CoverPartition.labels f).image (fun i => CoverPartition.cell f i \ removed)).filter Finset.Nonempty

theorem mem_keptCells {C : Finset (DoubleVertex V)} : C ∈ keptCells f removed ↔
    ∃ i ∈ CoverPartition.labels f, CoverPartition.cell f i \ removed = C ∧ C.Nonempty := by
  simp only [keptCells, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hC⟩
    exact ⟨i, hi, rfl, hC⟩
  · rintro ⟨i, hi, rfl, hC⟩
    exact ⟨⟨i, hi, rfl⟩, hC⟩

theorem keptCells_nonempty {C : Finset (DoubleVertex V)} (hC : C ∈ keptCells f removed) : C.Nonempty :=
  (Finset.mem_filter.mp hC).2

theorem keptCells_disjoint : ∀ C ∈ keptCells f removed, ∀ D ∈ keptCells f removed,
    C ≠ D → Disjoint C D := by
  intro C hC D hD hne
  obtain ⟨i, _, rfl, _⟩ := (mem_keptCells f removed).mp hC
  obtain ⟨j, _, rfl, _⟩ := (mem_keptCells f removed).mp hD
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h := (CoverPartition.mem_cell.mp (Finset.mem_sdiff.mp hx).1).symm.trans
    (CoverPartition.mem_cell.mp (Finset.mem_sdiff.mp hy).1)
  exact hne (h ▸ rfl)

theorem keptCells_stable (hs : CoverPartition.Symmetric coverFlip f)
    (hr : ∀ z, coverFlip z ∈ removed ↔ z ∈ removed) :
    ∀ C ∈ keptCells f removed, flipped C ∈ keptCells f removed := by
  intro C hC
  obtain ⟨i, _, rfl, ⟨x, hx⟩⟩ := (mem_keptCells f removed).mp hC
  have hx' := CoverPartition.mem_cell.mp (Finset.mem_sdiff.mp hx).1
  subst i
  refine (mem_keptCells f removed).mpr ⟨f (coverFlip x), CoverPartition.mem_labels f _, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_sdiff, CoverPartition.mem_cell, mem_flipped, hr]
    have hflip : coverFlip (coverFlip x) = x := by obtain ⟨b, v⟩ := x; cases b <;> rfl
    exact and_congr (by simpa only [hflip] using hs z (coverFlip x)) Iff.rfl
  · exact ⟨coverFlip x, mem_flipped.mpr (by simpa [coverFlip] using hx)⟩

theorem project_keptCells_iff (hr : ∀ z, coverFlip z ∈ removed ↔ z ∈ removed) (v : V) :
    v ∉ side removed false ↔ ∃ C ∈ keptCells f removed, v ∈ project C := by
  constructor
  · intro hv
    let x : DoubleVertex V := (false, v)
    let C := CoverPartition.cell f (f x) \ removed
    have hx : x ∈ C := Finset.mem_sdiff.mpr ⟨CoverPartition.mem_cell.mpr rfl, fun h => hv (mem_side.mpr h)⟩
    exact ⟨C, (mem_keptCells f removed).mpr ⟨f x, CoverPartition.mem_labels f x, rfl, ⟨x, hx⟩⟩,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  · rintro ⟨C, hC, hv⟩ hv'
    obtain ⟨i, _, rfl, _⟩ := (mem_keptCells f removed).mp hC
    obtain ⟨⟨tag, u⟩, hx, rfl⟩ := Finset.mem_image.mp hv
    have hrem := Finset.mem_sdiff.mp hx
    have hfalse := mem_side.mp hv'
    cases tag with
    | false => exact hrem.2 hfalse
    | true => exact hrem.2 ((hr (false, u)).mpr hfalse)

theorem card_side_le_cell (C : Finset (DoubleVertex V)) (tag : Bool) : (side C tag).card ≤ C.card := by
  have hsub : (side C tag).map (embedSide tag) ⊆ C := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hz
    exact mem_side.mp hv
  simpa only [Finset.card_map] using Finset.card_le_card hsub

end CoverCell

private theorem projected_side_count (B : Finset (Finset V)) (C : Finset V → Finset (DoubleVertex V))
    (hproj : ∀ S ∈ B, CoverCell.project (C S) = S)
    (hparts : ∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T)
    (hdisj : ∀ S ∈ B, CoverCell.flipped (C S) ≠ C S →
      Disjoint (CoverCell.side (C S) false) (CoverCell.side (C S) true))
    {d : ℝ} (hside : ∀ S ∈ B, ∀ tag, d ≤ ((CoverCell.side (C S) tag).card : ℝ))
    (hd : 0 ≤ d) {m : ℕ} (hthreshold : (Fintype.card V : ℝ) < (m + 1 : ℝ) * d) :
    ∑ S ∈ B, CoverCell.sideCount (C S) ≤ m := by
  have hA (S : Finset V) (hS : S ∈ B) : ((CoverCell.sideCount (C S) : ℕ) : ℝ) * d ≤ S.card := by
    by_cases hC : CoverCell.flipped (C S) = C S
    · rw [CoverCell.sideCount, if_pos hC, Nat.cast_one, one_mul, ← hproj S hS,
        ← CoverCell.side_eq_project_of_invariant hC false]
      exact hside S hS false
    · rw [CoverCell.sideCount, if_neg hC, ← hproj S hS, CoverCell.project_eq_union_sides,
        Finset.card_union_of_disjoint (hdisj S hS hC), Nat.cast_add]
      norm_num
      linarith only [hside S hS false, hside S hS true]
  have hpair : (B : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT hne
    exact hparts S hS T hT hne
  have hsum : ∑ S ∈ B, S.card ≤ Fintype.card V := by
    calc
      _ = (B.biUnion id).card := (Finset.card_biUnion hpair).symm
      _ ≤ _ := Finset.card_le_univ _
  have hbound : ((∑ S ∈ B, CoverCell.sideCount (C S) : ℕ) : ℝ) * d ≤ (Fintype.card V : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    exact (Finset.sum_le_sum hA).trans (by exact_mod_cast hsum)
  by_contra hnot
  have hcount : m + 1 ≤ ∑ S ∈ B, CoverCell.sideCount (C S) := Nat.succ_le_of_lt (lt_of_not_ge hnot)
  have hs : (m : ℝ) + 1 ≤ ((∑ S ∈ B, CoverCell.sideCount (C S) : ℕ) : ℝ) := by exact_mod_cast hcount
  exact (not_le_of_gt hthreshold) ((mul_le_mul_of_nonneg_right hs hd).trans hbound)

private theorem WeightedCell.LocalExpansion.side_card_lower {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {w : A → B → ℝ} {n D h t : ℝ}
    (C : WeightedCell.LocalExpansion w n D h t) :
    D - h ≤ (Fintype.card A : ℝ) ∧ D - h ≤ (Fintype.card B : ℝ) := by
  have hn : 0 < n / 40 := by have := C.n_pos; positivity
  have hA : 0 < Fintype.card A := by exact_mod_cast hn.trans_le C.card_left_ge
  have hB : 0 < Fintype.card B := by exact_mod_cast hn.trans_le C.card_right_ge
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hA
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hB
  constructor
  · refine (C.right_degree b).1.trans ?_
    unfold WeightedCell.degreeRight
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun u _ => C.weight_le u b))
  · refine (C.left_degree a).1.trans ?_
    unfold WeightedCell.degreeLeft
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun v _ => C.weight_le a v))

namespace CoverPartition.SurvivingCells

variable {X : Type} [Fintype X] [DecidableEq X] {w : UnitWeight X} {σ : X → X} {n : ℕ} {D : ℝ}
variable {scales : ℕ → ℝ}

noncomputable abbrev cutScale (P : SurvivingCells w σ n D scales) : ℝ := scales (P.index + 1)

noncomputable abbrev projectionLoss (P : SurvivingCells w σ n D scales) : ℝ :=
  18 * Real.sqrt (scales P.index) * (n : ℝ)

end CoverPartition.SurvivingCells

private theorem empty_weightedBlock (G : Multigraph V E) {q μ : ℕ} {K ε b β : ℝ} {L : ℕ}
    (hG : G.order = 0) : Nonempty (WeightedBlockDecomposition G q μ K ε b β L) := by
  have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hG
  exact ⟨{
    loss := 0, loss_nonneg := le_rfl, loss_small := by simp [hG]
    exceptional := ∅, exceptional_size := by simp
    blocks := ∅, cellFor := fun _ => ∅
    projection := by simp, nonempty_block := by simp, disjoint_blocks := by simp
    partition := fun v => (hV.false v).elim
    side_count := by simp, side_count_three := by simp
    ordinary_size := by simp, ordinary_degree := by simp, ordinary_walks := by simp
    bipartite_disjoint := by simp, bipartite_size := by simp
    bipartite_degree := by simp, bipartite_walks := by simp
  }⟩

set_option maxHeartbeats 700000 in
private theorem weightedBlock_of_surviving (G : Multigraph V E) {q μ : ℕ}
    (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ) {scales : ℕ → ℝ}
    (P : CoverPartition.SurvivingCells (G.doubleCover hμ hcap) coverFlip G.order ((q : ℝ) / μ) scales)
    {K ε : ℝ} (hn : 0 < G.order) (hD : (q : ℝ) / μ ≤ 2 * (G.order : ℝ))
    (ht : 0 < P.cutScale) (hh : P.projectionLoss ≤ P.cutScale * (G.order : ℝ) / 8)
    (hloss : P.projectionLoss ≤ ε * (G.order : ℝ))
    (hnear : (P.cutScale / 16) * (G.order : ℝ) ≤ (q : ℝ) / μ - P.projectionLoss - (G.order : ℝ) / 40)
    (hseed : (G.order : ℝ) / 40 ≤ (q : ℝ) / μ - P.projectionLoss - (P.cutScale / 32) * (G.order : ℝ))
    (hcount : (G.order : ℝ) < ((⌊K⌋₊ : ℝ) + 1) * ((q : ℝ) / μ - P.projectionLoss))
    (hcount3 : (G.order : ℝ) / 3 < (q : ℝ) / μ →
      (G.order : ℝ) < 4 * ((q : ℝ) / μ - P.projectionLoss))
    {k : ℕ} (hkEven : Even k) (hk : 8 / P.cutScale ≤ (k : ℝ)) :
    Nonempty (WeightedBlockDecomposition G q μ K ε ((P.cutScale / 32) ^ k) (P.cutScale / 32) (k + 1)) := by
  classical
  let n := G.order
  let W := G.doubleCover hμ hcap
  let D := (q : ℝ) / μ
  let t := P.cutScale
  let h := P.projectionLoss
  let cells := CoverCell.keptCells P.cellLabel P.removed
  let B := cells.image CoverCell.project
  let C (S : Finset V) : Finset (DoubleVertex V) :=
    if hS : S ∈ B then Classical.choose (Finset.mem_image.mp hS) else ∅
  have hCS (S : Finset V) (hS : S ∈ B) : C S ∈ cells ∧ CoverCell.project (C S) = S := by
    unfold C
    rw [dif_pos hS]
    exact Classical.choose_spec (Finset.mem_image.mp hS)
  have hCmem (S : Finset V) (hS : S ∈ B) : C S ∈ cells := (hCS S hS).1
  have hproj (S : Finset V) (hS : S ∈ B) : CoverCell.project (C S) = S := (hCS S hS).2
  have hStable : ∀ A ∈ cells, CoverCell.flipped A ∈ cells :=
    CoverCell.keptCells_stable P.cellLabel P.removed P.stable P.removed_symm
  have hParts := CoverCell.keptCells_disjoint P.cellLabel P.removed
  have hPair (S : Finset V) (hS : S ∈ B) (T : Finset V) (hT : T ∈ B) (hne : S ≠ T) : Disjoint S T :=
    CoverCell.projectedCells_disjoint cells hStable hParts hS hT hne
  have hSidesDisj (S : Finset V) (hS : S ∈ B) (hne : CoverCell.flipped (C S) ≠ C S) :
      Disjoint (CoverCell.side (C S) false) (CoverCell.side (C S) true) :=
    CoverCell.sides_disjoint_of_mates_disjoint
      (hParts (C S) (hCmem S hS) _ (hStable _ (hCmem S hS)) hne.symm)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ h := by dsimp [h, CoverPartition.SurvivingCells.projectionLoss]; positivity
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hdiff : 0 ≤ D - h := by
    have hpos : 0 ≤ (t / 32) * (n : ℝ) := by positivity
    change (n : ℝ) / 40 ≤ D - h - (t / 32) * (n : ℝ) at hseed
    linarith only [hseed, hpos, hn']
  have hexp (S : Finset V) (hS : S ∈ B) : WeightedCell.LocalExpansion (CoverCell.cellWeight W (C S)) n D h t := by
    obtain ⟨i, _, hi, hiC⟩ := (CoverCell.mem_keptCells P.cellLabel P.removed).mp (hCmem S hS)
    apply CoverCell.localExpansion_of_coverCell W (C S) n D h t hiC (CoverCell.doubleCover_same_side_zero G hμ hcap)
      hn' ht hD₀ hD h0 hh le_rfl ?_ ?_ hnear hseed
    · intro z hz
      rw [← hi] at hz ⊢
      exact ⟨P.degree_lower i z hz, P.degree_upper i z⟩
    · intro U hU hU₁ hU₂
      rw [← hi] at hU hU₂ ⊢
      have hU₁' : n ≤ 40 * U.card := by
        have hloc : (n : ℝ) ≤ 40 * (U.card : ℝ) := by linarith
        exact_mod_cast hloc
      have hU₂' : n ≤ 40 * ((CoverPartition.cell P.cellLabel i \ P.removed) \ U).card := by
        have hloc : (n : ℝ) ≤ 40 * (((CoverPartition.cell P.cellLabel i \ P.removed) \ U).card : ℝ) := by linarith
        exact_mod_cast hloc
      exact P.cut_lower i U hU hU₁' hU₂'
  have hsize (S : Finset V) (hS : S ∈ B) (tag : Bool) : D - h ≤ ((CoverCell.side (C S) tag).card : ℝ) := by
    have hb := (hexp S hS).side_card_lower
    cases tag
    · simpa only [Fintype.card_coe] using hb.1
    · simpa only [Fintype.card_coe] using hb.2
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have scale_lower {a : ℝ} (ha : D - h ≤ a / μ) : (q : ℝ) - μ * h ≤ a := by
    have ha' := (le_div_iff₀ hμ').mp ha
    have hDq : D * μ = (q : ℝ) := div_mul_cancel₀ _ hμ'.ne'
    nlinarith only [ha', hDq]
  refine ⟨{
    loss := h, loss_nonneg := h0, loss_small := hloss
    exceptional := CoverCell.side P.removed false
    exceptional_size := ?_
    blocks := B, cellFor := C, projection := hproj
    nonempty_block := ?_, disjoint_blocks := hPair, partition := ?_
    side_count := projected_side_count B C hproj hPair hSidesDisj hsize hdiff hcount
    side_count_three := fun h3 => projected_side_count B C hproj hPair hSidesDisj hsize hdiff (m := 3) (by
      rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num]
      exact hcount3 h3)
    ordinary_size := ?_, ordinary_degree := ?_, ordinary_walks := ?_
    bipartite_disjoint := hSidesDisj, bipartite_size := fun S hS _ => hsize S hS
    bipartite_degree := ?_, bipartite_walks := ?_
  }⟩
  · have hle : ((CoverCell.side P.removed false).card : ℝ) ≤ P.removed.card := by
      exact_mod_cast CoverCell.card_side_le_cell P.removed false
    dsimp [h, CoverPartition.SurvivingCells.projectionLoss]
    have hnonneg : 0 ≤ Real.sqrt (scales P.index) * (n : ℝ) := by positivity
    nlinarith only [hle, P.removed_card, hnonneg]
  · intro S hS
    obtain ⟨z, hz⟩ := CoverCell.keptCells_nonempty P.cellLabel P.removed (hCmem S hS)
    refine ⟨z.2, ?_⟩
    rw [← hproj S hS]
    exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
  · intro v
    rw [CoverCell.project_keptCells_iff P.cellLabel P.removed P.removed_symm v]
    constructor
    · rintro ⟨A, hA, hv⟩
      exact ⟨CoverCell.project A, Finset.mem_image.mpr ⟨A, hA, rfl⟩, hv⟩
    · rintro ⟨A, hA, hv⟩
      refine ⟨C A, hCmem A hA, ?_⟩
      rwa [hproj A hA]
  · intro S hS hfix
    rw [← hproj S hS, ← CoverCell.side_eq_project_of_invariant hfix false]
    exact hsize S hS false
  · intro S hS hfix a
    let x := (CoverCell.equalSetEquiv (CoverCell.side_eq_project_of_invariant hfix false)).symm a
    apply scale_lower
    have hdeg := CoverCell.ordinary_degree (C S) G hμ hcap hfix x
    change ((G.induce (CoverCell.project (C S))).degree
      (CoverCell.equalSetEquiv (CoverCell.side_eq_project_of_invariant hfix false) x) : ℝ) / μ =
      W.degreeInto (C S) (false, x) at hdeg
    simp only [x, Equiv.apply_symm_apply] at hdeg
    rw [hdeg, ← CoverCell.cellWeight_degree_left W (C S) (CoverCell.doubleCover_same_side_zero G hμ hcap) x]
    exact ((hexp S hS).left_degree x).1
  · intro S hS hfix a b
    simpa only [Nat.add_sub_cancel, mul_pow] using CoverCell.ordinary_many_odd_walks (C S) G hμ hcap
      (hexp S hS) hfix a b k hkEven hk
  · intro S hS hne u
    have hdisj := hSidesDisj S hS hne
    apply scale_lower
    rcases u with a | b
    · rw [CoverCell.bipartite_degree_left _ _ hμ hcap hdisj a,
        ← CoverCell.cellWeight_degree_left W (C S) (CoverCell.doubleCover_same_side_zero G hμ hcap) a]
      exact ((hexp S hS).left_degree a).1
    · rw [CoverCell.bipartite_degree_right _ _ hμ hcap hdisj b,
        ← CoverCell.cellWeight_degree_right W (C S) (CoverCell.doubleCover_same_side_zero G hμ hcap) b]
      exact ((hexp S hS).right_degree b).1
  · intro S hS hne a b
    simpa only [Nat.add_sub_cancel, mul_pow] using CoverCell.bipartite_many_odd_walks (C S) G hμ hcap
      (hexp S hS) (hSidesDisj S hS hne) a b k hkEven hk

set_option maxHeartbeats 900000 in
/-- Appendix A.1, with a finite list of length/coefficient pairs independent of
the order and multiplicity of the multigraph. -/
theorem weightedBlock_theorem : WeightedBlockTheorem := by
  classical
  intro K hK hK' ε hε
  obtain ⟨ladder⟩ := CoverPartition.exists_blockLadder hK hK' ε
    (fun b L hb hb' hL hL' => (hε b L hb hb' hL hL').1)
  let scales := ladder.scale
  let ζ := scales 0 / 2
  let outcomes (j : ℕ) : ℝ × ℕ :=
    (CoverPartition.blockWalkCoefficient (scales (j + 1)), CoverPartition.blockWalkLength (scales (j + 1)))
  let table := (Finset.range 20).image outcomes
  have hζ : 0 < ζ := by dsimp [ζ, scales]; have := ladder.pos 0; positivity
  refine ⟨ζ, hζ, table, ?_⟩
  intro V E _ _ _ G q μ hμ hdegree hcap hlo hhi hdef
  by_cases hn : 0 < G.order
  swap
  · let t := scales 1
    let L := CoverPartition.blockWalkLength t
    let β := t / 32
    let b := CoverPartition.blockWalkCoefficient t
    have ht : 0 < t := ladder.pos 1
    have ht' : t < 1 / 1000000 := ladder.small 1
    have hm : (b, L) ∈ table := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by decide), rfl⟩
    exact ⟨b, β, L, hm, by dsimp [β]; positivity, by dsimp [β]; linarith, rfl,
      CoverPartition.blockWalkLength_odd t, CoverPartition.blockWalkLength_at_least_three ht,
      empty_weightedBlock G (by omega)⟩
  let n := G.order
  let D := (q : ℝ) / (μ : ℝ)
  let W := G.doubleCover hμ hcap
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hμ' : 0 < (μ : ℝ) := by exact_mod_cast hμ
  have hK₀ : 0 < K := by linarith
  have hD6 : (n : ℝ) / 6 ≤ D :=
    (div_le_div_of_nonneg_left hn'.le hK₀ hK'.le).trans hlo
  have hWmax : ∀ x, W.degree x ≤ D := G.doubleCover_degree_le hμ hcap hdegree
  have hInv : Function.Involutive (coverFlip : DoubleVertex V → DoubleVertex V) := by
    rintro ⟨tag, v⟩
    cases tag <;> rfl
  have hSize : Fintype.card (DoubleVertex V) = 2 * n := by simp [DoubleVertex, n, Multigraph.order]
  have hinit : (∑ x : DoubleVertex V, (D - W.degree x)) ≤ scales 0 * (n : ℝ) ^ 2 := by
    change (∑ x : DoubleVertex V, ((q : ℝ) / μ - (G.doubleCover hμ hcap).degree x)) ≤ _
    rw [G.doubleCover_total_deficit]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    calc
      _ ≤ 2 * ((ζ * (μ : ℝ) * (n : ℝ) ^ 2) * (μ : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdef (inv_nonneg.mpr hμ'.le)) (by norm_num)
      _ = _ := by dsimp [ζ]; field_simp
  obtain ⟨P⟩ := CoverPartition.exists_surviving_cells W coverFlip hInv hn hSize hD6 hWmax scales
    ladder.monotone (fun j _ => ladder.pos j) (fun j _ => (ladder.small j).le)
    (fun j hj => (ladder.backwards j hj).1) hinit (G.doubleCover_flip hμ hcap)
  let t := P.cutScale
  let s := 18 * Real.sqrt (scales P.index)
  let L := CoverPartition.blockWalkLength t
  let k := L - 1
  let b := (t / 32) ^ k
  let β := t / 32
  have ht : 0 < t := ladder.pos (P.index + 1)
  have ht' : t < 1 / 1000000 := ladder.small (P.index + 1)
  have hsmall : s < t / 8 ∧ s < ε b L ∧ s < 1 / 100 ∧
      s < (1 / K - 1 / ((⌊K⌋₊ : ℝ) + 1)) / 2 ∧ s < (1 / K - 1 / 6) / 2 :=
    ladder.backwards P.index P.index_lt
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hl : k + 1 = L := by dsimp [k]; have := CoverPartition.blockWalkLength_at_least_three ht; omega
  have hkOdd : Odd (k + 1) := by rw [hl]; exact CoverPartition.blockWalkLength_odd t
  have hkEven : Even k := by obtain ⟨a, ha⟩ := hkOdd; exact ⟨a, by omega⟩
  have hk : 8 / t ≤ (k : ℝ) := by
    have hℓ : (k : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hl
    linarith only [hℓ, CoverPartition.blockWalkLength_lower t]
  have hm : (b, k + 1) ∈ table := by
    rw [hl]
    exact Finset.mem_image.mpr ⟨P.index, Finset.mem_range.mpr P.index_lt, rfl⟩
  have hh : P.projectionLoss ≤ t * (n : ℝ) / 8 := by
    have hs := mul_le_mul_of_nonneg_right hsmall.1.le hn'.le
    change s * (n : ℝ) ≤ _
    nlinarith only [hs]
  have htol : P.projectionLoss ≤ ε b (k + 1) * (n : ℝ) := by
    rw [hl]
    exact mul_le_mul_of_nonneg_right hsmall.2.1.le hn'.le
  have h100 : P.projectionLoss ≤ (n : ℝ) / 100 := by
    have hs := mul_le_mul_of_nonneg_right hsmall.2.2.1.le hn'.le
    change s * (n : ℝ) ≤ _
    linarith only [hs]
  have htn := mul_le_mul_of_nonneg_right ht'.le hn'.le
  have hnear : (t / 16) * (n : ℝ) ≤ D - P.projectionLoss - (n : ℝ) / 40 :=
    by nlinarith only [hD6, h100, htn, hn']
  have hseed : (n : ℝ) / 40 ≤ D - P.projectionLoss - (t / 32) * (n : ℝ) :=
    by nlinarith only [hD6, h100, htn, hn']
  let J : ℝ := (⌊K⌋₊ : ℝ) + 1
  have hJ : 0 < J := by dsimp [J]; positivity
  have hCount : (n : ℝ) < J * (D - P.projectionLoss) := by
    have hs : s < 1 / K - 1 / J := by linarith only [hs₀, hsmall.2.2.2.1]
    have hsm := mul_lt_mul_of_pos_right hs hn'
    have hdiv : (n : ℝ) / J < D - P.projectionLoss := by
      have hEqK : (1 / K) * (n : ℝ) = (n : ℝ) / K := by ring
      have hEqJ : (1 / J) * (n : ℝ) = (n : ℝ) / J := by ring
      change s * (n : ℝ) < _ at hsm
      rw [sub_mul, hEqK, hEqJ] at hsm
      change (n : ℝ) / K ≤ D at hlo
      change _ < D - s * (n : ℝ)
      linarith only [hsm, hlo]
    simpa only [mul_comm] using (div_lt_iff₀ hJ).mp hdiv
  have hCount3 (h3 : (n : ℝ) / 3 < D) : (n : ℝ) < 4 * (D - P.projectionLoss) :=
    by linarith only [h3, h100, hn']
  refine ⟨b, β, k + 1, hm, by dsimp [β]; positivity, by dsimp [β]; linarith, ?_, hkOdd, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel, b, β]
  · rw [hl]
    exact CoverPartition.blockWalkLength_at_least_three ht
  · exact weightedBlock_of_surviving G hμ hcap P hn hhi ht hh htol hnear hseed hCount hCount3 hkEven hk

end Stiebitz
