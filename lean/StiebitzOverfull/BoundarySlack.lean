import StiebitzOverfull.RegularizationGroups

namespace Stiebitz.Multigraph

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E)

omit [Fintype V] in
private theorem between_union_card {Y A B : Finset V}
    (hYA : Disjoint Y A) (hYB : Disjoint Y B) (hAB : Disjoint A B) :
    (G.betweenEdges Y (A ∪ B)).card = (G.betweenEdges Y A).card + (G.betweenEdges Y B).card := by
  have hun : G.betweenEdges Y (A ∪ B) = G.betweenEdges Y A ∪ G.betweenEdges Y B := by
    ext e
    simp only [mem_betweenEdges, mem_union]
    tauto
  have hd : Disjoint (G.betweenEdges Y A) (G.betweenEdges Y B) := by
    apply disjoint_left.mpr
    intro e he hf
    rcases G.mem_betweenEdges.mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
      rcases G.mem_betweenEdges.mp hf with ⟨ht', hh'⟩ | ⟨ht', hh'⟩
    · exact disjoint_left.mp hAB hh hh'
    · exact disjoint_left.mp hYB ht ht'
    · exact disjoint_left.mp hYA ht' ht
    · exact disjoint_left.mp hAB ht ht'
  rw [hun, card_union_of_disjoint hd]

/-- Exact regular-shore slack after charging twice the cut edges at the
selected endpoints `Y`. The remaining term from edges inside `Y` is
nonnegative and can be dropped. -/
theorem shore_selected_slack_of_degree {q : ℕ} {X Y : Finset V}
    (hr : ∀ v ∈ X, G.degree v = q) (hYX : Y ⊆ X) :
    ((G.cutEdges X).card : ℤ) - 2 * ((G.betweenEdges Y Xᶜ).card : ℤ) =
      (q : ℤ) * ((X.card : ℤ) - 2 * (Y.card : ℤ)) -
        2 * ((G.insideEdges (X \ Y)).card : ℤ) + 2 * ((G.insideEdges Y).card : ℤ) := by
  have hdis : Disjoint Y (X \ Y) := by
    apply disjoint_left.mpr
    intro v hv hs
    exact (mem_sdiff.mp hs).2 hv
  have hYXc : Disjoint Y Xᶜ := by
    apply disjoint_left.mpr
    intro v hv hw
    exact (mem_compl.mp hw) (hYX hv)
  have hXXc : Disjoint (X \ Y) Xᶜ := by
    apply disjoint_left.mpr
    intro v hv hw
    exact (mem_compl.mp hw) (mem_sdiff.mp hv).1
  have hxsplit : Y ∪ (X \ Y) = X := by
    ext v
    simp only [mem_union, mem_sdiff]
    have h := @hYX v
    tauto
  have hysplit : (X \ Y) ∪ Xᶜ = Yᶜ := by
    ext v
    simp only [mem_union, mem_sdiff, mem_compl]
    have h := @hYX v
    tauto
  have heq := G.insideEdges_union_card_of_disjoint hdis
  rw [hxsplit] at heq
  have hy := G.between_union_card hdis hYXc hXXc
  rw [hysplit] at hy
  change (G.cutEdges Y).card = _ at hy
  have saturated (S : Finset V) (hS : S ⊆ X) :
      (∑ v ∈ S, G.degree v) = q * S.card := by
    rw [show (∑ v ∈ S, G.degree v) = ∑ _v ∈ S, q from
      sum_congr rfl fun v hv => hr v (hS hv)]
    simp [Nat.mul_comm]
  have hcutX := G.sum_degree_eq_twice_inside_add_cut X
  have hcutY := G.sum_degree_eq_twice_inside_add_cut Y
  rw [saturated X Subset.rfl] at hcutX
  rw [saturated Y hYX] at hcutY
  zify at heq hy hcutX hcutY
  linarith

theorem regular_shore_selected_slack {q : ℕ} (hr : G.Regular q) {X Y : Finset V} (hYX : Y ⊆ X) :
    ((G.cutEdges X).card : ℤ) - 2 * ((G.betweenEdges Y Xᶜ).card : ℤ) =
      (q : ℤ) * ((X.card : ℤ) - 2 * (Y.card : ℤ)) -
        2 * ((G.insideEdges (X \ Y)).card : ℤ) + 2 * ((G.insideEdges Y).card : ℤ) :=
  G.shore_selected_slack_of_degree (fun v _ => hr v) hYX

theorem shore_selected_slack_lower_of_degree {q μ : ℕ} (hμ : G.maxMultiplicity ≤ μ)
    {X Y : Finset V} (hr : ∀ v ∈ X, G.degree v = q) (hYX : Y ⊆ X) :
    (q : ℤ) * ((X.card : ℤ) - 2 * (Y.card : ℤ)) -
        (μ : ℤ) * ((X.card : ℤ) - (Y.card : ℤ)) * ((X.card : ℤ) - (Y.card : ℤ) - 1) ≤
      ((G.cutEdges X).card : ℤ) - 2 * ((G.betweenEdges Y Xᶜ).card : ℤ) := by
  have heq := G.shore_selected_slack_of_degree hr hYX
  have hcount := G.twice_inside_le_multiplicity_bound hμ (X \ Y)
  have hcard := card_sdiff_add_card_eq_card hYX
  have hlo := card_le_card hYX
  by_cases hn : X.card = Y.card
  · have he : X = Y := (eq_of_subset_of_card_le hYX hn.le).symm
    subst Y
    rw [sdiff_self] at heq
    have hz : G.insideEdges (⊥ : Finset V) = ∅ := by ext e; simp
    have hp : 0 ≤ ((G.insideEdges X).card : ℤ) := by positivity
    rw [hz, card_empty] at heq
    push_cast at heq
    linarith
  · have hpos : 1 ≤ (X \ Y).card := by omega
    zify [hpos] at hcount
    have hcard' : ((X \ Y).card : ℤ) = (X.card : ℤ) - (Y.card : ℤ) := by omega
    rw [hcard'] at hcount
    have hh : 0 ≤ ((G.insideEdges Y).card : ℤ) := by positivity
    linarith

theorem regular_shore_selected_slack_lower {q μ : ℕ} (hr : G.Regular q) (hμ : G.maxMultiplicity ≤ μ)
    {X Y : Finset V} (hYX : Y ⊆ X) :
    (q : ℤ) * ((X.card : ℤ) - 2 * (Y.card : ℤ)) -
        (μ : ℤ) * ((X.card : ℤ) - (Y.card : ℤ)) * ((X.card : ℤ) - (Y.card : ℤ) - 1) ≤
      ((G.cutEdges X).card : ℤ) - 2 * ((G.betweenEdges Y Xᶜ).card : ℤ) :=
  G.shore_selected_slack_lower_of_degree hμ (fun v _ => hr v) hYX

end Stiebitz.Multigraph

namespace Stiebitz

/-- The numerical tail of the small-label slack estimate in Appendix B.
It leaves more than six units to absorb the deficit-leaf error. -/
theorem ambient_endpoint_slack_gt_six (D μ b y : ℚ) (hμ : 1 ≤ μ) (hD : 720 < D) (hb₁ : D / 2 ≤ b)
    (hb₂ : b ≤ D + 19 / 20) (hy₁ : 0 ≤ y) (hy₂ : y ≤ 3) :
    6 < (μ * D) * (b - 2 * y) - μ * (b - y) * (b - y - 1) := by
  have hb : 360 < b := by linarith
  have hpos : 0 ≤ b - 2 * y := by linarith
  have hyprod : y * (y + 1) ≤ 12 := by
    calc
      _ ≤ 3 * (y + 1) := mul_le_mul_of_nonneg_right hy₂ (by linarith)
      _ ≤ 12 := by linarith
  have hDprod : -(19 / 20) * b ≤ (D - b) * (b - 2 * y) := by
    calc
      _ ≤ -(19 / 20) * (b - 2 * y) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hpos
  have hterm : 6 < (D - b) * (b - 2 * y) + b - y * (y + 1) := by linarith
  have hscale := mul_lt_mul_of_pos_left hterm (show 0 < μ by linarith)
  have heq : (μ * D) * (b - 2 * y) - μ * (b - y) * (b - y - 1) =
      μ * ((D - b) * (b - 2 * y) + b - y * (y + 1)) := by ring
  rw [heq]
  linarith

end Stiebitz
