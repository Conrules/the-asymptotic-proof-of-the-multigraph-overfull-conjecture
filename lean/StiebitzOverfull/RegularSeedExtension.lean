import StiebitzOverfull.RegularApplication
import StiebitzOverfull.RegularBipartitePalette
import StiebitzOverfull.RegularSingleBalance

/-! Complete the reserved seed after colouring its exterior. Both the ordinary
and bipartite cases use the actual weighted block of the partition. -/

namespace Stiebitz

open Finset
open scoped BigOperators

namespace ReserveApplication

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} (A : ReserveApplication P R q μ)

private theorem saturated_of_exterior_subset (hreg : R.Regular q) {X : Finset E}
    (hX : X ⊆ R.insideEdges A.seed) (C : R.ColouringOn Xᶜ q) :
    ∀ v ∉ A.seed, ∀ i : Fin q, i ∈ C.coloursAt v := by
  intro v hv i
  apply C.coverage_of_full_degree _ i
  rw [R.onEdges_degree, inter_eq_left.mpr, ← Multigraph.degree]
  · exact hreg v
  · intro e he
    apply mem_compl.mpr
    intro hx
    obtain ⟨ht, hh⟩ := R.mem_insideEdges.mp (hX hx)
    exact (R.mem_incidentEdges.mp he).elim (fun he => hv (he ▸ ht)) (fun he => hv (he ▸ hh))

set_option maxHeartbeats 600000 in
/-- After greedy insertion of the internal same-side copies, balance the
two shore cover counts and colour the actual crossing copies. -/
theorem finish_bipartite_of_palette (balance : ColourClassBalancing)
    (hμ : 0 < μ) (hq : 0 < q) (heven : Even R.order) (hreg : R.Regular q)
    (hmult : R.maxMultiplicity ≤ μ)
    (hfix : CoverCell.flipped (A.partition.cellFor A.seed) ≠ A.partition.cellFor A.seed)
    (hpalette : UniformPaletteAt A.β A.b A.L (η A.b A.L) (M A.b A.L))
    (C : R.ColouringOn (R.insideEdges A.seed)ᶜ q) :
    R.EdgeColorable q := by
  let cell := A.partition.cellFor A.seed
  let L := CoverCell.side cell false
  let U := CoverCell.side cell true
  let X := R.betweenEdges L U
  let H := CoverCell.bipartiteBlock cell R
  let K := PaletteGeometry.bipartite (CoverCell.bipartiteLeft cell)
  have hd : Disjoint L U := A.partition.bipartite_disjoint A.seed A.seed_mem hfix
  have hseed : L ∪ U = A.seed :=
    (CoverCell.project_eq_union_sides cell).symm.trans (A.partition.projection A.seed A.seed_mem)
  have hL : L ⊆ A.seed := hseed ▸ subset_union_left
  have hU : U ⊆ A.seed := hseed ▸ subset_union_right
  have hX : X ⊆ R.insideEdges A.seed := by
    intro e he
    rcases R.mem_betweenEdges.mp he with h | h
    · exact R.mem_insideEdges.mpr ⟨hL h.1, hU h.2⟩
    · exact R.mem_insideEdges.mpr ⟨hU h.1, hL h.2⟩
  obtain ⟨C'⟩ := A.bipartite_seed_add_within hreg hμ hq hfix C
  change R.ColouringOn Xᶜ q at C'
  have hs := A.saturated_of_exterior_subset hreg hX C'
  have hpar (i : Fin q) : C'.coveredCount i (L ∪ U) % 2 = (L ∪ U).card % 2 := by
    rw [hseed]
    exact C'.coveredCount_parity_eq_card_of_saturated_compl A.seed heven hs i
  have hcross : (∑ v ∈ L, (R.onEdges X).degree v) = ∑ v ∈ U, (R.onEdges X).degree v := by
    apply (R.onEdges X).sum_degree_eq_of_crossing L U hd
    intro e _
    exact R.mem_betweenEdges.mp e.property
  have hmean := C'.sum_coveredDifference L U (fun v _ => hreg v) (fun v _ => hreg v)
    (by rw [show (Xᶜ)ᶜ = X from compl_compl X]; exact hcross)
  obtain ⟨D, hsat, hbal, hspread⟩ := C'.balance_one_signed balance L U hd (hseed ▸ hs) hpar hmean
  let I₀ : H.ExactInclusion R X := CoverCell.bipartiteExactInclusion cell R hd
  let I : H.ExactInclusion R (Xᶜ)ᶜ := {
    vertex := I₀.vertex
    edge := I₀.edge.trans (CoverCell.equalSetEquiv (compl_compl X).symm)
    tail_eq e := I₀.tail_eq e
    head_eq e := I₀.head_eq e
  }
  have hdegree (v : V) (hv : v ∈ A.seed) : ((R.onEdges Xᶜ).degree v : ℝ) ≤ μ * A.partition.loss := by
    have hside : v ∈ L ∨ v ∈ U := Finset.mem_union.mp (hseed.symm ▸ hv)
    let u := CoverCell.bipartiteVertex cell v hside
    have hu : I₀.vertex u = v := CoverCell.bipartiteValue_vertex cell v hside
    have hdense := A.partition.bipartite_degree A.seed A.seed_mem hfix u
    change (q : ℝ) - μ * A.partition.loss ≤ (H.degree u : ℝ) at hdense
    rw [I₀.degree_eq, hu] at hdense
    have hd := (R.onEdges_degree_add_compl X v).trans (hreg v)
    have hd' : ((R.onEdges X).degree v : ℝ) + (R.onEdges Xᶜ).degree v = q := by exact_mod_cast hd
    linarith only [hdense, hd']
  have hbound : ((∑ v ∈ A.seed, (R.onEdges Xᶜ).degree v : ℕ) : ℝ) ≤ q * (6 * A.partition.loss) := by
    have hsize := (Nat.cast_le.mpr (card_le_univ A.seed)).trans A.size_upper
    have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
    have hmul : (A.seed.card : ℝ) * μ ≤ 6 * (q : ℝ) := by
      apply (le_div_iff₀ hμ').mp
      rw [mul_div_assoc]
      exact hsize
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _v ∈ A.seed, (μ : ℝ) * A.partition.loss :=
        sum_le_sum fun v hv => hdegree v hv
      _ = (A.seed.card : ℝ) * ((μ : ℝ) * A.partition.loss) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hmul A.partition.loss_nonneg
        nlinarith only [h]
  have hS (i : Fin q) : (D.coveredCount i A.seed : ℝ) ≤ 6 * A.partition.loss + 4 := by
    have hspread' (i j : Fin q) : (D.edgeCount i : ℝ) ≤ D.edgeCount j + 2 := by
      exact_mod_cast hspread i j
    have h := D.coveredCount_le_of_saturated_compl A.seed hbound
      (fun i v hv => hsat v (hseed.symm ▸ hv) i) hspread' i
    norm_num at h
    exact h
  have hscale : K.scale = A.partition.blockScale A.seed := by
    change max (CoverCell.bipartiteLeft cell).card (CoverCell.bipartiteLeft cell)ᶜ.card = _
    rw [CoverCell.bipartiteLeft_card, CoverCell.bipartiteLeft_compl_card, Fintype.card_coe, Fintype.card_coe,
      WeightedBlockDecomposition.blockScale, if_neg hfix]
  have hwalk : K.hasWalks (H.heavyAdj A.β μ) A.b A.L := by
    have hk : K.scale ≤ R.order := hscale.symm ▸
      (A.partition.blockScale_le_card A.seed_mem).trans (card_le_univ A.seed)
    have hb : 0 ≤ A.b := by rw [A.coefficient]; exact pow_nonneg A.β_pos.le _
    have hc := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg K.scale : (0 : ℝ) ≤ K.scale)
        (Nat.cast_le.mpr hk) (A.L - 1)) hb
    rintro (u | u) (v | v) huv
    · exact (huv.2 (CoverCell.bipartiteLeft_inl cell v)).elim
    · exact hc.trans (A.partition.bipartite_walks A.seed A.seed_mem hfix u v)
    · exact (CoverCell.bipartiteLeft_not_inr cell u huv.1).elim
    · exact (CoverCell.bipartiteLeft_not_inr cell u huv.1).elim
  have hpaletteBound : 6 * A.partition.loss + 4 ≤ η A.b A.L * (K.scale : ℝ) :=
    hscale.symm ▸ A.seed_palette_omissions
  have hvertex (u : ↥L ⊕ ↥U) :
      ((R.onEdges Xᶜ).degree (I.vertex u) : ℝ) ≤ η A.b A.L * μ * K.scale := by
    have hv : I.vertex u ∈ A.seed := by
      cases u with
      | inl l => exact hL l.property
      | inr r => exact hU r.property
    have h := hdegree (I.vertex u) hv
    have h' := mul_le_mul_of_nonneg_left hpaletteBound (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
    have hp : 0 ≤ (μ : ℝ) * (5 * A.partition.loss + 4) := by
      have hl := A.partition.loss_nonneg
      positivity
    nlinarith only [h, h', hp]
  have pal := I.bipartite_palette_conditions D (CoverCell.bipartiteLeft cell) L U
    (CoverCell.bipartiteVertex_map_left cell R hd) (CoverCell.bipartiteVertex_map_right cell R hd)
    (fun u => hreg (I.vertex u)) _ _ hvertex hbal
    (fun i => (Nat.cast_le.mpr (D.coveredCount_le_of_subset i hL)).trans ((hS i).trans hpaletteBound))
    (fun i => (Nat.cast_le.mpr (D.coveredCount_le_of_subset i hU)).trans ((hS i).trans hpaletteBound))
  exact I.extend_from_exact_palette D (hpalette H K q μ _ hμ
    ((CoverCell.bipartiteBlock_maxMultiplicity_le cell R hd).trans hmult)
    (hscale.symm ▸ A.seed_palette_order) (CoverCell.bipartiteBlock_respects cell R hd) hwalk pal)

end ReserveApplication

/-- The final reserved block can be completed from its given uniform palette
lemma. The separate balancing input can be discharged by the audited bridge. -/
theorem seedPaletteExtension_of_balancing (balance : ColourClassBalancing) : SeedPaletteExtension := by
  intro V E _ _ _ _ η M P R q μ A hμ heven hreg hcap hp hc
  by_cases hq : q = 0
  · subst q
    let : IsEmpty E := ⟨fun e => by
      have h := Finset.card_pos.mpr ⟨e, R.mem_incidentEdges.mpr (Or.inl rfl)⟩
      change 0 < R.degree (R.tail e) at h
      rw [hreg] at h
      exact (Nat.lt_irrefl _ h)⟩
    exact R.edgeColorable_of_isEmpty 0
  obtain ⟨c, hcol⟩ := hc
  let C : R.ColouringOn (R.insideEdges A.seed)ᶜ q := ⟨c, hcol⟩
  by_cases hfix : CoverCell.flipped (A.partition.cellFor A.seed) = A.partition.cellFor A.seed
  · obtain ⟨D, _, hspread⟩ := C.balance_one_plain balance A.seed
      (fun v hv i => A.seed_saturated hreg C i v hv)
    exact A.finish_ordinary_of_palette hμ heven hreg hcap hfix D (fun a b => by
      exact_mod_cast (hspread a b).trans (Nat.add_le_add_left (by decide : 1 ≤ 2) (D.edgeCount b)))
      (fun H K pal Hμ cap order respects walks conditions =>
        hp H K q μ pal Hμ cap order respects walks conditions)
  · exact A.finish_bipartite_of_palette balance hμ (Nat.pos_of_ne_zero hq) heven hreg hcap hfix hp C

end Stiebitz
