import StiebitzOverfull.PaletteBucketBisection
import StiebitzOverfull.PalettePathLowerBounds
import Mathlib.Algebra.Order.Floor.Ring

/-! Transfer the real rounding margin to the integer requests, conserve
the two child palette rows, and handle an empty bipartite shore. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.PaletteRepair

theorem intDeficit_natAbs_floor {g : ℤ} {bound : ℝ} (h : |(g : ℝ)| ≤ bound) :
    g.natAbs ≤ ⌊bound⌋₊ := by
  apply Nat.le_floor
  simpa only [Nat.cast_natAbs, Int.cast_abs] using h

variable {V C : Type} [DecidableEq C]

theorem BalancedBucketSplit.sum_palette_card {P : V → Finset C} {ε : ℝ} {parent : Finset C}
    (split : BalancedBucketSplit P ε parent) (v : V) :
    ∑ b, (layerPalette P (split.bucket b) v).card = (layerPalette P parent v).card := by
  have apart : Disjoint (split.bucket true) (split.bucket false) := by
    apply disjoint_left.mpr
    intro c ht hf
    obtain ⟨side, _, unique⟩ := split.colors c (split.subset true ht)
    have eq : true = false := (unique true ht).trans (unique false hf).symm
    cases eq
  have rowApart : Disjoint (layerPalette P (split.bucket true) v)
      (layerPalette P (split.bucket false) v) :=
    apart.mono inter_subset_right inter_subset_right
  have total : layerPalette P (split.bucket true) v ∪ layerPalette P (split.bucket false) v =
      layerPalette P parent v := by
    ext c
    simp only [mem_union, layerPalette, mem_inter]
    constructor
    · rintro (⟨hp, ht⟩ | ⟨hp, hf⟩)
      · exact ⟨hp, split.subset true ht⟩
      · exact ⟨hp, split.subset false hf⟩
    · rintro ⟨hp, hc⟩
      obtain ⟨side, hside, _⟩ := split.colors c hc
      cases side
      · exact Or.inr ⟨hp, hside⟩
      · exact Or.inl ⟨hp, hside⟩
  rw [Fintype.sum_bool, ← card_union_of_disjoint rowApart, total]

#audit_mathlib_axioms intDeficit_natAbs_floor
#audit_mathlib_axioms BalancedBucketSplit.sum_palette_card

end Stiebitz.PaletteRepair

namespace Stiebitz.PaletteGeometry

open PalettePathCounting

/-- A bipartite block with an empty side has no crossing support edges.
Otherwise every vertex has an endpoint on the opposite side. -/
theorem oddEndpoints_or_no_edges {V : Type} [Fintype V] [DecidableEq V] (K : PaletteGeometry V)
    (Adj : V → V → Prop) (h : K.respects Adj) :
    (∀ x, ∃ y, oddPathEndpoints K x y) ∨ (∀ x y, ¬ Adj x y) := by
  cases K with
  | ordinary =>
    exact Or.inl (fun x => ⟨x, Or.inl trivial⟩)
  | bipartite A =>
    by_cases hn : A.Nonempty
    · by_cases ho : Aᶜ.Nonempty
      · obtain ⟨a, ha⟩ := hn
        obtain ⟨b, hb⟩ := ho
        left
        intro x
        by_cases hx : x ∈ A
        · exact ⟨b, Or.inl ⟨hx, mem_compl.mp hb⟩⟩
        · exact ⟨a, Or.inr ⟨ha, hx⟩⟩
      · right
        intro x y edge
        have hx : x ∈ A := by
          by_contra notIn
          exact ho ⟨x, mem_compl.mpr notIn⟩
        exact ho ⟨y, mem_compl.mpr ((h x y edge).mp hx)⟩
    · right
      intro x y edge
      exact hn ⟨x, (h x y edge).mpr (fun hy => hn ⟨y, hy⟩)⟩

#audit_mathlib_axioms oddEndpoints_or_no_edges

end Stiebitz.PaletteGeometry
