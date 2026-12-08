import StiebitzOverfull.BoundarySmallCover
import StiebitzOverfull.BoundaryScale
import Mathlib.Algebra.Order.Floor.Semiring

/-! The zero-active-block clause of the ambient boundary lemma, including
its prescribed private leaf augmentation. -/

namespace Stiebitz

open Finset

namespace Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (F : Multigraph V E)

theorem colourable_of_small_rational_cover {q μ : ℕ} {α : ℚ} (O : Finset V)
    (hcover : ∀ e : E, F.tail e ∈ O ∨ F.head e ∈ O)
    (hq : 0 < q) (hμ : 0 < μ) (hα : 0 ≤ α) (hsmall : 3 * α < 1)
    (hdeg : F.maxDegree ≤ q) (hcap : F.maxMultiplicity ≤ μ)
    (hO : (O.card : ℚ) ≤ α * ((q : ℚ) / μ))
    (hlow : ∀ v ∉ O, (F.degree v : ℚ) ≤ α * q) : F.EdgeColorable q := by
  let d : ℕ := ⌊α * (q : ℚ)⌋₊
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hμ' : (0 : ℚ) < μ := by exact_mod_cast hμ
  have hd : (d : ℚ) ≤ α * q := Nat.floor_le (mul_nonneg hα hq'.le)
  have hmul : (μ : ℚ) * O.card ≤ α * q := by
    rw [mul_comm]
    apply (le_div_iff₀ hμ').mp
    rw [mul_div_assoc]
    exact hO
  have hmx : ((max d (μ * O.card) : ℕ) : ℚ) ≤ α * q := by
    by_cases h : d ≤ μ * O.card
    · rw [max_eq_right h, Nat.cast_mul]; exact hmul
    · rw [max_eq_left (Nat.le_of_not_ge h)]; exact hd
  refine F.colourable_of_small_vertex_cover O hcover hdeg hcap
    (fun v hv => Nat.le_floor (hlow v hv)) ?_
  have hthree := mul_lt_mul_of_pos_right hsmall hq'
  have htotal : 2 * ((max d (μ * O.card) : ℕ) : ℚ) + (μ : ℚ) * O.card < q := by
    nlinarith only [hmx, hmul, hthree]
  exact_mod_cast htotal

/-- With no active blocks, a colouring of the original copies extends
to the precise graph with private deficiency leaves. -/
theorem boundaryColourable_of_colourable_no_blocks {q : ℕ} (O : Finset V)
    (labels : V → Option (Fin 0)) (h : F.EdgeColorable q) :
    F.BoundaryColourable q O labels ∅ := by
  obtain ⟨c, hc⟩ := h
  let C : F.ColouringOn univ q := ⟨fun e => c e, (F.onEdgesEmbedding univ).properColoring hc⟩
  obtain ⟨D, _⟩ := C.exists_extend_privateLeafSlots F O
  have hkeep : F.privateLeavesRetained q O univ = univ := by
    classical
    ext e
    cases e <;> simp [privateLeavesRetained]
  have hJ := D.whole hkeep
  let J := F.withPrivateLeaves q O
  let B := F.privateLeafBoundary q O labels
  have hB : B.EdgeColorable q :=
    (J.onEdgesEmbedding (J.boundaryCopies (Sum.elim labels (fun _ => none)))).edgeColorable hJ
  obtain ⟨g, hg⟩ := hB
  exact ⟨⟨fun e => g e, (B.onEdgesEmbedding univ).properColoring hg⟩, fun i => i.elim0,
    fun v hv => (notMem_empty v hv).elim⟩

end Multigraph

/-- The ambient lemma when there are no active blocks. There is no need
for the erased-edge colouring or odd capacity in this case. -/
theorem boundaryAmbient_zero {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : Multigraph V E) (q μ : ℕ) (seed : Finset V) (copies : Finset E)
    (labels : V → Option (Fin 0))
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hreg : R.Regular q) (hmult : R.maxMultiplicity ≤ μ)
    (hdis : Disjoint copies (R.insideEdges seed))
    (hsmall : (seedᶜ.card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ))
    (hlow : ∀ v ∈ seed, ((R.onEdges copies).degree v : ℚ) ≤ boundaryTolerance * q) :
    (R.onEdges copies).BoundaryColourable q seedᶜ labels ∅ := by
  let F := R.onEdges copies
  have hq : 0 < q := by
    by_contra! h
    have hzero : q = 0 := Nat.eq_zero_of_le_zero h
    have hc := boundaryDegreeRatio_gt_720
    simp [hzero] at hD
    linarith
  have hα : 0 ≤ boundaryTolerance := by
    unfold boundaryTolerance
    exact div_nonneg boundaryEdgeFraction_pos.le (by norm_num)
  have hα' : 3 * boundaryTolerance < 1 := by
    unfold boundaryTolerance
    linarith only [boundaryEdgeFraction_le_one]
  apply F.boundaryColourable_of_colourable_no_blocks seedᶜ labels
  refine F.colourable_of_small_rational_cover seedᶜ ?_ hq hμ hα hα' ?_ ?_ hsmall ?_
  · intro e
    change R.tail e.val ∈ seedᶜ ∨ R.head e.val ∈ seedᶜ
    by_contra! h
    exact disjoint_left.mp hdis e.property (R.mem_insideEdges.mpr
      ⟨by simpa using h.1, by simpa using h.2⟩)
  · exact (R.onEdges_maxDegree_le copies).trans ((R.maxDegree_le_iff q).mpr fun v => (hreg v).le)
  · exact (R.onEdges_maxMultiplicity_le copies).trans hmult
  · intro v hv
    exact hlow v (by simpa using hv)



/-- The ambient boundary assertion at a fixed number of active labels. -/
def BoundaryAmbientCase (k : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : Multigraph V E) (q μ : ℕ) (seed : Finset V) (copies : Finset E)
    (labels : V → Option (Fin k)),
    let D : ℚ := (q : ℚ) / μ
    let F := R.onEdges copies
    let O := seedᶜ
    let U := exceptionalVertices O labels
    1 ≤ μ → boundaryDegreeRatio ≤ D → Even R.order → R.Regular q → R.maxMultiplicity ≤ μ →
    (R.order : ℚ) ≤ 5 * D + 19 / 4 → D / 2 ≤ (seed.card : ℚ) →
    Disjoint copies (R.insideEdges seed) → F.OddCapacity q →
    (∃ e : ↥copies, (F.onEdges (univ.erase e)).EdgeColorable q) →
    (∀ v ∈ seed, (F.degree v : ℚ) ≤ boundaryTolerance * q ∧ labels v = none) →
    k ≤ 4 → (U.card : ℚ) ≤ boundaryTolerance * D → F.BoundaryBlocksDense q labels →
    F.BoundaryColourable q O labels ∅

theorem boundaryAmbientCase_zero : BoundaryAmbientCase 0 := by
  intro V E _ _ _ _ R q μ S copies labels
  dsimp only
  intro hμ hD _ hreg hcap _ _ hdis _ _ hlow _ hsmall _
  have hlabels (v : V) : labels v = none := by
    cases h : labels v with
    | none => rfl
    | some i => exact i.elim0
  have hcard : (exceptionalVertices Sᶜ labels).card = Sᶜ.card := by
    simp [exceptionalVertices, hlabels]
  exact boundaryAmbient_zero R q μ S copies labels hμ hD hreg hcap hdis
    (hcard ▸ hsmall) (fun v hv => (hlow v hv).1)

/-- Only the positive-block cases remain after the small-cover argument. -/
theorem boundaryAmbient_of_positive_cases
    (positive : ∀ k : ℕ, 0 < k → BoundaryAmbientCase k) : BoundaryAmbientTheorem := by
  intro V E _ _ _ _ R q μ S copies k labels
  dsimp only
  intro hμ hD heven hreg hcap hN hS hdis hodd herase
    hlow hk hsmall hdense
  have entry : BoundaryAmbientCase k := by
    cases k with
    | zero => exact boundaryAmbientCase_zero
    | succ k => exact positive _ (Nat.succ_pos _)
  exact entry V E R q μ S copies labels hμ hD heven hreg hcap hN hS hdis hodd herase hlow hk hsmall hdense

end Stiebitz
