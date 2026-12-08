import StiebitzOverfull.PaletteBisectionTree
import StiebitzOverfull.PaletteBernoulliRounding

/-! Round both the palette and omission rows inside the current colour
bucket, on the original colour indices at every node. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.PaletteRepair

variable {V C : Type} [DecidableEq C]

structure BalancedBucketSplit (P : V → Finset C) (ε : ℝ) (parent : Finset C) where
  bucket : Bool → Finset C
  colors : ∀ c ∈ parent, ∃! b, c ∈ bucket b
  subset : ∀ b, bucket b ⊆ parent
  palette_error : ∀ b v, |((layerPalette P (bucket b) v).card : ℝ) -
    ((layerPalette P parent v).card : ℝ) / 2| ≤ ε
  omission_error : ∀ b v, |((layerOmissions P (bucket b) v).card : ℝ) -
    ((layerOmissions P parent v).card : ℝ) / 2| ≤ ε

theorem BalancedBucketSplit.omission_le {P : V → Finset C} {ε : ℝ} {parent : Finset C}
    (split : BalancedBucketSplit P ε parent) (b : Bool) (v : V) :
    ((layerOmissions P (split.bucket b) v).card : ℝ) ≤
      ((layerOmissions P parent v).card : ℝ) / 2 + ε := by
  linarith only [(abs_le.mp (split.omission_error b v)).2]

/-- The Bernoulli rounding acts on the subtype of colours in the parent.
Mapping the children back preserves the counts of both kinds of rows. -/
theorem exists_balanced_bucket_split [Fintype V] (P : V → Finset C) (m : ℕ)
    (hm : 10 ^ 12 ≤ m) (hV : Fintype.card V ≤ 2 * m) (parent : Finset C) :
    Nonempty (BalancedBucketSplit P ((m : ℝ) ^ (2 / 3 : ℝ)) parent) := by
  classical
  let emb : ↥parent ↪ C := Function.Embedding.subtype _
  let row (v : V) : Finset ↥parent := univ.filter (fun c => c.val ∈ P v)
  obtain ⟨B, hB⟩ := Stiebitz.PaletteFractional.exists_balanced_palette_split row m hm hV
  let side (b : Bool) : Finset ↥parent := if b then B else Bᶜ
  let bucket (b : Bool) := (side b).map emb
  have mem_emb (S : Finset ↥parent) (c : C) :
      c ∈ S.map emb ↔ ∃ h : c ∈ parent, (⟨c, h⟩ : ↥parent) ∈ S := by
    constructor
    · intro hc
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hc
      exact ⟨x.property, hx⟩
    · rintro ⟨hc, hS⟩
      exact mem_map.mpr ⟨⟨c, hc⟩, hS, rfl⟩
  have m_univ : (univ : Finset ↥parent).map emb = parent := by
    ext c
    rw [mem_emb]
    simp
  have palette (S : Finset ↥parent) (v : V) :
      (row v ∩ S).card = (layerPalette P (S.map emb) v).card := by
    rw [← card_map emb]
    congr 1
    ext c
    rw [mem_emb, layerPalette, mem_inter, mem_emb]
    constructor
    · rintro ⟨hc, h⟩
      obtain ⟨hp, hS⟩ := mem_inter.mp h
      exact ⟨(mem_filter.mp hp).2, hc, hS⟩
    · rintro ⟨hp, hc, hS⟩
      exact ⟨hc, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, hS⟩⟩
  have omissions (S : Finset ↥parent) (v : V) :
      ((row v)ᶜ ∩ S).card = (layerOmissions P (S.map emb) v).card := by
    rw [← card_map emb]
    congr 1
    ext c
    rw [mem_emb, layerOmissions, mem_sdiff, mem_emb]
    constructor
    · rintro ⟨hc, h⟩
      obtain ⟨hp, hS⟩ := mem_inter.mp h
      exact ⟨⟨hc, hS⟩, fun h => (mem_compl.mp hp) (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    · rintro ⟨⟨hc, hS⟩, hp⟩
      exact ⟨hc, mem_inter.mpr ⟨mem_compl.mpr (fun h => hp (mem_filter.mp h).2), hS⟩⟩
  have parent_palette (v : V) : (row v).card = (layerPalette P parent v).card := by
    simpa only [inter_univ, m_univ] using palette univ v
  have parent_omissions (v : V) : (row v)ᶜ.card = (layerOmissions P parent v).card := by
    simpa only [inter_univ, m_univ] using omissions univ v
  have mem_child (b : Bool) (c : ↥parent) : c.val ∈ bucket b ↔ c ∈ side b := by
    change c.val ∈ (side b).map emb ↔ _
    rw [mem_emb]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨c.property, h⟩⟩
  refine ⟨⟨bucket, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    let a : ↥parent := ⟨c, hc⟩
    have specification (b : Bool) : c ∈ bucket b ↔ if b then a ∈ B else a ∉ B := by
      cases b
      · simpa [side] using mem_child false a
      · simpa [side] using mem_child true a
    by_cases ha : a ∈ B
    · refine ⟨true, (specification true).mpr (by simpa using ha), ?_⟩
      intro b h
      cases b
      · have hn : a ∉ B := by simpa using (specification false).mp h
        exact (hn ha).elim
      · rfl
    · refine ⟨false, (specification false).mpr (by simpa using ha), ?_⟩
      intro b h
      cases b
      · rfl
      · exact (ha (by simpa using (specification true).mp h)).elim
  · intro b c hc
    exact ((mem_emb (side b) c).mp hc).choose
  · intro b v
    change |((layerPalette P ((side b).map emb) v).card : ℝ) -
      ((layerPalette P parent v).card : ℝ) / 2| ≤ _
    rw [← palette, ← parent_palette]
    cases b
    · exact (hB v).2.1.le
    · exact (hB v).1.le
  · intro b v
    change |((layerOmissions P ((side b).map emb) v).card : ℝ) -
      ((layerOmissions P parent v).card : ℝ) / 2| ≤ _
    rw [← omissions, ← parent_omissions]
    cases b
    · exact (hB v).2.2.2.le
    · exact (hB v).2.2.1.le

#audit_mathlib_axioms exists_balanced_bucket_split

end Stiebitz.PaletteRepair
