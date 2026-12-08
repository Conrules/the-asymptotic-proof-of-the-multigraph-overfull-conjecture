import StiebitzOverfull.PaletteBundleLayers
import StiebitzOverfull.LayerArithmetic

/-! Iterate the original Appendix A.3 bisections on the same bundle
coordinates. The depth bounds account for all levels simultaneously. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteRepair

/-- The leaves of a full binary tree of a given depth. -/
def BisectionLeaf : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × BisectionLeaf n

instance (n : ℕ) : Fintype (BisectionLeaf n) := by
  induction n with
  | zero => exact (inferInstance : Fintype Unit)
  | succ n ih =>
    letI := ih
    exact (inferInstance : Fintype (Bool × BisectionLeaf n))

instance (n : ℕ) : DecidableEq (BisectionLeaf n) := by
  induction n with
  | zero => exact (inferInstance : DecidableEq Unit)
  | succ n ih =>
    letI := ih
    exact (inferInstance : DecidableEq (Bool × BisectionLeaf n))

theorem card_bisectionLeaf (n : ℕ) : Fintype.card (BisectionLeaf n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bool × BisectionLeaf n) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

variable {V I C : Type} [DecidableEq C]

/-- The original palette incidences assigned to one bucket. -/
def layerPalette (P : V → Finset C) (bucket : Finset C) (v : V) : Finset C :=
  (P v) ∩ bucket

/-- The original palette omissions assigned to one bucket. -/
def layerOmissions (P : V → Finset C) (bucket : Finset C) (v : V) : Finset C :=
  bucket \ P v

/-- A node carries exact palette degrees and the error bounds at its own
depth, relative to the single original graph and palette bucket. -/
structure ValidBisectionNode (incident : V → Finset I) (P : V → Finset C) (ε : ℝ)
    (original : I → ℕ) (colors : Finset C) (level : ℕ) (bucket : Finset C) (count : I → ℕ) : Prop where
  degree : ∀ v, ∑ e ∈ incident v, count e = (layerPalette P bucket v).card
  multiplicity_error : ∀ e, |(count e : ℝ) - (original e : ℝ) / 2 ^ level| ≤ 3
  omission_error : ∀ v, ((layerOmissions P bucket v).card : ℝ) ≤
    ((layerOmissions P colors v).card : ℝ) / 2 ^ level + 2 * ε

/-- A completed bisection with exact child degree rows. Each pair of
children conserves its literal colour bucket and each bundle count. -/
structure PaletteBisection (incident : V → Finset I) (P : V → Finset C)
    (ε : ℝ) (parent : Finset C) (copies : I → ℕ) where
  bucket : Bool → Finset C
  count : Bool → I → ℕ
  colors : ∀ c ∈ parent, ∃! b, c ∈ bucket b
  subset : ∀ b, bucket b ⊆ parent
  conserve : ∀ e, ∑ b, count b e = copies e
  degree : ∀ b v, ∑ e ∈ incident v, count b e = (layerPalette P (bucket b) v).card
  multiplicity_error : ∀ b e, |(count b e : ℝ) - (copies e : ℝ) / 2| ≤ 3 / 2
  omission_error : ∀ b v, ((layerOmissions P (bucket b) v).card : ℝ) ≤
    ((layerOmissions P parent v).card : ℝ) / 2 + ε

theorem PaletteBisection.child_valid
    {incident : V → Finset I} {P : V → Finset C} {ε : ℝ} {original : I → ℕ}
    {colors parent : Finset C} {level : ℕ} {copies : I → ℕ}
    (S : PaletteBisection incident P ε parent copies)
    (h : ValidBisectionNode incident P ε original colors level parent copies) (b : Bool) :
    ValidBisectionNode incident P ε original colors (level + 1) (S.bucket b) (S.count b) := by
  refine ⟨S.degree b, fun e => ?_, fun v => ?_⟩
  · have eq : (S.count b e : ℝ) - (original e : ℝ) / 2 ^ (level + 1) =
        ((S.count b e : ℝ) - (copies e : ℝ) / 2) +
          ((copies e : ℝ) - (original e : ℝ) / 2 ^ level) / 2 := by
      rw [pow_succ, div_mul_eq_div_div]
      ring
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [S.multiplicity_error b e, h.multiplicity_error e]
  · rw [pow_succ, div_mul_eq_div_div]
    linarith only [S.omission_error b v, h.omission_error v]

/-- Iterate the bisection construction through every node, producing
all leaves with the original per-bundle totals and disjoint colour buckets. -/
theorem exists_palette_bisection_leaves
    (incident : V → Finset I) (P : V → Finset C) (ε : ℝ) (hε : 0 ≤ ε)
    (original : I → ℕ) (colors : Finset C)
    (root : ∀ v, ∑ e ∈ incident v, original e = (layerPalette P colors v).card)
    (depth : ℕ)
    (split : ∀ level < depth, ∀ (parent : Finset C) (copies : I → ℕ),
      ValidBisectionNode incident P ε original colors level parent copies →
      Nonempty (PaletteBisection incident P ε parent copies)) :
    ∃ (bucket : BisectionLeaf depth → Finset C) (count : BisectionLeaf depth → I → ℕ),
      (∀ c ∈ colors, ∃! i, c ∈ bucket i) ∧ (∀ i, bucket i ⊆ colors) ∧
      (∀ e, ∑ i, count i e = original e) ∧
      ∀ i, ValidBisectionNode incident P ε original colors depth (bucket i) (count i) := by
  classical
  have go (remaining : ℕ) : ∀ level, level + remaining = depth →
      ∀ (parent : Finset C) (copies : I → ℕ),
      ValidBisectionNode incident P ε original colors level parent copies →
      ∃ (bucket : BisectionLeaf remaining → Finset C) (count : BisectionLeaf remaining → I → ℕ),
      (∀ c ∈ parent, ∃! i, c ∈ bucket i) ∧ (∀ i, bucket i ⊆ parent) ∧
      (∀ e, ∑ i, count i e = copies e) ∧
      ∀ i, ValidBisectionNode incident P ε original colors depth (bucket i) (count i) := by
    induction remaining with
    | zero =>
      intro level hlevel parent copies valid
      refine ⟨fun _ => parent, fun _ => copies, ?_, fun _ => Subset.rfl, ?_, fun _ => ?_⟩
      · intro c hc
        exact ⟨(), hc, fun i _ => Subsingleton.elim (α := Unit) i ()⟩
      · intro e
        change ∑ _ : Unit, copies e = copies e
        simp
      · have h : level = depth := by omega
        exact h ▸ valid
    | succ remaining ih =>
      intro level hlevel parent copies valid
      obtain ⟨node⟩ := split level (by omega) parent copies valid
      have children (b : Bool) := ih (level + 1) (by omega) (node.bucket b) (node.count b)
        (node.child_valid valid b)
      choose buckets counts unique sub totals all using children
      let bucket (i : BisectionLeaf (remaining + 1)) := buckets i.1 i.2
      let count (i : BisectionLeaf (remaining + 1)) := counts i.1 i.2
      refine ⟨bucket, count, ?_, fun i => (sub i.1 i.2).trans (node.subset i.1), ?_,
        fun i => all i.1 i.2⟩
      · intro c hc
        obtain ⟨b, hb, only⟩ := node.colors c hc
        obtain ⟨w, hw, only'⟩ := unique b c hb
        refine ⟨(b, w), hw, ?_⟩
        rintro ⟨b', w'⟩ hw'
        have hb' := only b' (sub b' w' hw')
        subst b'
        exact Prod.ext rfl (only' w' hw')
      · intro e
        change (∑ i : Bool × BisectionLeaf remaining, counts i.1 i.2 e) = _
        rw [Fintype.sum_prod_type]
        simp_rw [totals]
        exact node.conserve e
  exact go depth 0 (zero_add _) colors original
    ⟨root, fun e => by simp, fun v => by simp; linarith only [hε]⟩

#audit_mathlib_axioms exists_palette_bisection_leaves

end Stiebitz.PaletteRepair
