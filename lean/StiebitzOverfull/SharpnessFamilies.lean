import StiebitzOverfull.SharpnessMultiplicity
import StiebitzOverfull.SharpnessUpper

/-! The two expansions of the Petersen core and the regular sharpness example. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Petersen

def Expanded (allOuter : Bool) (v : Vertex) : Prop :=
  v.val < 5 ∧ (allOuter = true ∨ v ≠ 0)

instance (allOuter : Bool) (v : Vertex) : Decidable (Expanded allOuter v) :=
  inferInstanceAs (Decidable (v.val < 5 ∧ (allOuter = true ∨ v ≠ 0)))

private def sizes (s : ℕ) (allOuter : Bool) (v : Vertex) : ℕ :=
  if Expanded allOuter v then s else 1

private def layers (μ s : ℕ) (allOuter : Bool) (v : Vertex) : ℕ :=
  if Expanded allOuter v then μ else μ * s

private theorem budget_ge_three {μ s : ℕ} (hμ : 0 < μ) (hs : 3 ≤ s) :
    3 ≤ μ * s := by
  have h : 1 * s ≤ μ * s := Nat.mul_le_mul_right s (by omega)
  omega

theorem degree_index {μ s : ℕ} (hμ : 0 < μ) (hs : 3 ≤ s) :
    μ * s - 3 + 3 = μ * s := Nat.sub_add_cancel (budget_ge_three hμ hs)

/-- If `allOuter` is true, all outer vertices are expanded. Otherwise x₀ is retained. -/
noncomputable def expansion (μ s : ℕ) (allOuter : Bool) (hμ : 0 < μ)
    (hs : Odd s) (hs3 : 3 ≤ s) : OddExpansion (weighted (μ * s - 3)) := by
  refine OddExpansion.ofSizes (B := weighted (μ * s - 3)) (q := μ * s)
    (fun v => (weighted_degree (μ * s - 3) v).trans (degree_index hμ hs3))
    (sizes s allOuter) (layers μ s allOuter) ?_ ?_
  · intro v
    unfold sizes
    split
    · exact hs
    · decide
  · intro v
    by_cases h : Expanded allOuter v <;> simp [sizes, layers, h, Nat.mul_comm]

private theorem unrelated_positions : ∀ (p p' : Position),
    (tail p = tail p' ∧ head p = head p') ∨
    (tail p = head p' ∧ head p = tail p') → p = p' := by decide

private theorem weighted_multiplicity_le_one (k : ℕ) (v w : Vertex)
    (h : ∀ p, (tail p = v ∧ head p = w) ∨ (tail p = w ∧ head p = v) → Cycle p) :
    (weighted k).multiplicity v w ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  rintro ⟨p,a⟩ ⟨p',a'⟩ he hf
  have hp : (tail p = v ∧ head p = w) ∨ (tail p = w ∧ head p = v) :=
    (weighted k).mem_edgesBetween.mp he
  have hp' : (tail p' = v ∧ head p' = w) ∨ (tail p' = w ∧ head p' = v) :=
    (weighted k).mem_edgesBetween.mp hf
  have heq : p = p' := by
    apply unrelated_positions
    rcases hp with ⟨ht,hh⟩ | ⟨ht,hh⟩ <;> rcases hp' with ⟨ht',hh'⟩ | ⟨ht',hh'⟩
    · exact Or.inl ⟨ht.trans ht'.symm, hh.trans hh'.symm⟩
    · exact Or.inr ⟨ht.trans hh'.symm, hh.trans ht'.symm⟩
    · exact Or.inr ⟨ht.trans hh'.symm, hh.trans ht'.symm⟩
    · exact Or.inl ⟨ht.trans ht'.symm, hh.trans hh'.symm⟩
  subst p'
  have hw : weight k p = 1 := if_pos (h p hp)
  have ha : a.val < 1 := hw ▸ a.isLt
  have ha' : a'.val < 1 := hw ▸ a'.isLt
  exact congrArg (Sigma.mk p) (Fin.ext (by omega))

private theorem unexpanded_positions : ∀ (b : Bool) (p : Position),
    ¬ Expanded b (tail p) → ¬ Expanded b (head p) →
    (b = true ∨ (tail p ≠ 0 ∧ head p ≠ 0)) → Cycle p := by decide

theorem expansion_multiplicity_le (μ s : ℕ) (b : Bool) (hμ : 0 < μ)
    (hs : Odd s) (hs3 : 3 ≤ s)
    {x y : (expansion μ s b hμ hs hs3).Vertex}
    (h0 : b = true ∨ (x.1 ≠ 0 ∧ y.1 ≠ 0)) :
    (expansion μ s b hμ hs hs3).graph.multiplicity x y ≤ μ := by
  let D := expansion μ s b hμ hs hs3
  change D.graph.multiplicity x y ≤ μ
  by_cases hxy : x.1 = y.1
  · rcases x with ⟨v,x⟩
    rcases y with ⟨w,y⟩
    dsimp at hxy
    subst w
    by_cases h : x = y
    · subst y
      simp
    · have hn : 1 < D.size v := by
        have : Nontrivial (ZMod (D.size v)) := ⟨⟨x,y,h⟩⟩
        simpa only [ZMod.card] using (Fintype.one_lt_card (α := ZMod (D.size v)))
      have he : Expanded b v := by
        by_contra hm
        change 1 < sizes s b v at hn
        simp [sizes, hm] at hn
      change D.graph.multiplicity (D.vertex v x) (D.vertex v y) ≤ μ
      rw [D.multiplicity_within v h]
      change (if Expanded b v then μ else μ * s) ≤ μ
      simp [he]
  · by_cases hx : Expanded b x.1
    · have hh : D.layers x.1 = μ := if_pos hx
      exact (D.multiplicity_across_le_layers hxy).trans hh.le
    by_cases hy : Expanded b y.1
    · have hh : D.layers y.1 = μ := if_pos hy
      rw [D.graph.multiplicity_comm]
      exact (D.multiplicity_across_le_layers (Ne.symm hxy)).trans hh.le
    have hbase : (weighted (μ*s-3)).multiplicity x.1 y.1 ≤ 1 := by
      apply weighted_multiplicity_le_one
      intro p hp
      rcases hp with ⟨ht,hh⟩ | ⟨ht,hh⟩
      · apply unexpanded_positions b p
        · rwa [ht]
        · rwa [hh]
        · rwa [ht,hh]
      · apply unexpanded_positions b p
        · rwa [ht]
        · rwa [hh]
        · simpa only [ht,hh,and_comm] using h0
    exact (D.multiplicity_across_le_base hxy).trans (hbase.trans (by omega))

theorem expansion_blockOne_attains (μ s : ℕ) (b : Bool) (hμ : 0 < μ)
    (hs : Odd s) (hs3 : 3 ≤ s) :
    ∃ x y : (expansion μ s b hμ hs hs3).Vertex,
      x.1 = 1 ∧ y.1 = 1 ∧ (expansion μ s b hμ hs hs3).graph.multiplicity x y = μ := by
  let D := expansion μ s b hμ hs hs3
  have he : Expanded b 1 := by simp [Expanded]
  have hsz : D.size 1 = s := if_pos he
  have hl : D.layers 1 = μ := if_pos he
  have : Nontrivial (ZMod (D.size 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [ZMod.card, hsz]
    omega)
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (ZMod (D.size 1))
  exact ⟨D.vertex 1 x, D.vertex 1 y, rfl, rfl, (D.multiplicity_within 1 hxy).trans hl⟩

theorem expansion_order (μ s : ℕ) (b : Bool) (hμ : 0 < μ) (hs : Odd s) (hs3 : 3 ≤ s) :
    (expansion μ s b hμ hs hs3).graph.order = if b then 5 * s + 5 else 4 * s + 6 := by
  rw [OddExpansion.order_eq]
  change (∑ v : Vertex, sizes s b v) = _
  cases b <;> simp (config := { decide := true }) [Fin.sum_univ_succ, sizes, Expanded] <;> omega

theorem expansion_regular (μ s : ℕ) (b : Bool) (hμ : 0 < μ) (hs : Odd s) (hs3 : 3 ≤ s) :
    (expansion μ s b hμ hs hs3).graph.Regular (μ * s) := by
  intro v
  exact (((expansion μ s b hμ hs hs3).liftCover (twofoldCover (μ*s-3))).regular v).trans
    (degree_index hμ hs3)

theorem expansion_capacity (μ s : ℕ) (b : Bool) (hμ : 0 < μ) (hs : Odd s) (hs3 : 3 ≤ s) :
    (expansion μ s b hμ hs hs3).graph.OddCapacity (μ * s) := by
  intro S hS
  have h := (expansion μ s b hμ hs hs3).oddCapacity (twofoldCover (μ*s-3)) S hS
  exact h.trans (Nat.mul_le_mul_right _ (degree_index hμ hs3).le)

theorem expansion_not_colorable (μ s : ℕ) (b : Bool) (hμ : 0 < μ) (hs : Odd s) (hs3 : 3 ≤ s) :
    ¬ (expansion μ s b hμ hs hs3).graph.EdgeColorable (μ * s) := by
  intro hc
  let D := expansion μ s b hμ hs hs3
  exact D.not_edgeColorable (twofoldCover (μ*s-3)) (weighted_not_edgeColorable (μ*s-3))
    (Eq.mpr (congrArg D.graph.EdgeColorable (degree_index hμ hs3)) hc)

theorem expansion_colorable_upper (μ s : ℕ) (b : Bool) (hμ : 0 < μ) (hs : Odd s) (hs3 : 3 ≤ s) :
    (expansion μ s b hμ hs hs3).graph.EdgeColorable (μ * s + 1) := by
  have he : μ * s - 3 + 4 = μ * s + 1 := by have := degree_index hμ hs3; omega
  rw [← he]
  exact (expansion μ s b hμ hs hs3).edgeColorable_of_base
    (weighted_edgeColorable_plus_one (μ*s-3))

set_option maxHeartbeats 0 in
/-- The full regular witness in the paper's sharpness appendix. -/
theorem regular_sharpness_example (μ s : ℕ) (hμ : 0 < μ) (hs : Odd s) (hs3 : 3 ≤ s) :
    let G := (expansion μ s true hμ hs hs3).graph
    G.order = 5 * s + 5 ∧ G.Regular (μ * s) ∧ G.maxDegree = μ * s ∧
    G.maxMultiplicity = μ ∧ G.OddCapacity (μ * s) ∧ G.chromaticIndex = μ * s + 1 := by
  let D := expansion μ s true hμ hs hs3
  change D.graph.order = 5 * s + 5 ∧ D.graph.Regular (μ * s) ∧
    D.graph.maxDegree = μ * s ∧ D.graph.maxMultiplicity = μ ∧
    D.graph.OddCapacity (μ * s) ∧ D.graph.chromaticIndex = μ * s + 1
  have hreg := expansion_regular μ s true hμ hs hs3
  refine ⟨expansion_order μ s true hμ hs hs3, hreg, ?_, ?_,
    expansion_capacity μ s true hμ hs hs3, ?_⟩
  · exact le_antisymm ((D.graph.maxDegree_le_iff _).mpr (fun v => (hreg v).le))
      ((hreg (D.vertex 0 0)).symm.le.trans (D.graph.degree_le_maxDegree (D.vertex 0 0)))
  · apply le_antisymm
    · exact (D.graph.maxMultiplicity_le_iff μ).mpr
        (fun x y => expansion_multiplicity_le μ s true hμ hs hs3 (Or.inl rfl))
    · obtain ⟨x, y, _, _, he⟩ := expansion_blockOne_attains μ s true hμ hs hs3
      exact he.symm.le.trans (D.graph.multiplicity_le_maxMultiplicity x y)
  · have hu := D.graph.edgeColorable_iff_chromaticIndex_le.mp
      (expansion_colorable_upper μ s true hμ hs hs3)
    have hl : ¬ D.graph.chromaticIndex ≤ μ * s := by
      intro hl
      exact expansion_not_colorable μ s true hμ hs hs3 (D.graph.edgeColorable_iff_chromaticIndex_le.mpr hl)
    omega

end Stiebitz.Petersen

