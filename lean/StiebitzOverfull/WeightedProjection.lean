import StiebitzOverfull.WeightedCover
import StiebitzOverfull.WeightedReach
import StiebitzOverfull.Critical
import StiebitzOverfull.PaletteInterfaces

/-!
# Projecting cells of the weighted double cover

A fixed cell gives one ordinary block. A pair of exchanged cells gives one
bipartite block with disjoint sides. Different cell orbits have disjoint
projections.
-/

namespace Stiebitz.CoverCell

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def side (C : Finset (DoubleVertex V)) (tag : Bool) : Finset V :=
  Finset.univ.filter (fun v => (tag, v) ∈ C)

@[simp] theorem mem_side {C : Finset (DoubleVertex V)} {tag : Bool} {v : V} :
    v ∈ side C tag ↔ (tag, v) ∈ C := by simp [side]

def embedSide (tag : Bool) : V ↪ DoubleVertex V :=
  ⟨fun v => (tag, v), fun _ _ h => congrArg Prod.snd h⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem embedSide_apply (tag : Bool) (v : V) : embedSide tag v = (tag, v) := rfl

def flipped (C : Finset (DoubleVertex V)) : Finset (DoubleVertex V) := C.map coverFlip.toEmbedding

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_flipped {C : Finset (DoubleVertex V)} {z : DoubleVertex V} :
    z ∈ flipped C ↔ coverFlip z ∈ C := Finset.mem_map_equiv

@[simp] theorem side_flipped (C : Finset (DoubleVertex V)) (tag : Bool) :
    side (flipped C) tag = side C (!tag) := by
  ext v
  simp [coverFlip]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem flipped_flipped (C : Finset (DoubleVertex V)) : flipped (flipped C) = C := by
  ext z
  simp [coverFlip]

def project (C : Finset (DoubleVertex V)) : Finset V := C.image Prod.snd

theorem project_eq_union_sides (C : Finset (DoubleVertex V)) :
    project C = side C false ∪ side C true := by
  ext v
  simp only [project, Finset.mem_image, Finset.mem_union, mem_side]
  constructor
  · rintro ⟨⟨tag, u⟩, hu, rfl⟩
    cases tag with
    | false => exact Or.inl hu
    | true => exact Or.inr hu
  · rintro (h | h)
    · exact ⟨(false, v), h, rfl⟩
    · exact ⟨(true, v), h, rfl⟩

@[simp] theorem project_flipped (C : Finset (DoubleVertex V)) : project (flipped C) = project C := by
  simp [project_eq_union_sides, union_comm]

theorem sides_eq_of_invariant {C : Finset (DoubleVertex V)} (hC : flipped C = C) :
    side C false = side C true := by
  have h := side_flipped C false
  rw [hC] at h
  exact h

theorem side_eq_project_of_invariant {C : Finset (DoubleVertex V)} (hC : flipped C = C) (b : Bool) :
    side C b = project C := by
  rw [project_eq_union_sides, ← sides_eq_of_invariant hC, Finset.union_idempotent]
  cases b
  · rfl
  · exact (sides_eq_of_invariant hC).symm

theorem sides_disjoint_of_mates_disjoint {C : Finset (DoubleVertex V)} (hC : Disjoint C (flipped C)) :
    Disjoint (side C false) (side C true) := by
  rw [Finset.disjoint_left]
  intro v hv₀ hv₁
  have h₀ : (false, v) ∈ C := mem_side.mp hv₀
  have h₁ : (false, v) ∈ flipped C := mem_flipped.mpr (mem_side.mp hv₁)
  exact Finset.disjoint_left.mp hC h₀ h₁

omit [Fintype V] in
theorem sameOrbit_of_project_intersects (cells : Finset (Finset (DoubleVertex V)))
    (hstable : ∀ C ∈ cells, flipped C ∈ cells)
    (hdisj : ∀ C ∈ cells, ∀ D ∈ cells, C ≠ D → Disjoint C D)
    {C D : Finset (DoubleVertex V)} (hC : C ∈ cells) (hD : D ∈ cells)
    {v : V} (hvC : v ∈ project C) (hvD : v ∈ project D) : C = D ∨ flipped C = D := by
  have eq_of_shared {X Y : Finset (DoubleVertex V)} (hX : X ∈ cells) (hY : Y ∈ cells)
      {z : DoubleVertex V} (hzX : z ∈ X) (hzY : z ∈ Y) : X = Y := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj X hX Y hY hne) hzX hzY
  obtain ⟨⟨x, u⟩, hx, rfl⟩ := Finset.mem_image.mp hvC
  obtain ⟨⟨y, v⟩, hy, hyu⟩ := Finset.mem_image.mp hvD
  change v = u at hyu
  subst v
  cases x <;> cases y
  · exact Or.inl (eq_of_shared hC hD hx hy)
  · exact Or.inr (eq_of_shared (hstable C hC) hD (mem_flipped.mpr hx) hy)
  · exact Or.inr (eq_of_shared (hstable C hC) hD (mem_flipped.mpr hx) hy)
  · exact Or.inl (eq_of_shared hC hD hx hy)

/-- The images of the cell orbits are pairwise disjoint. -/
theorem projectedCells_disjoint (cells : Finset (Finset (DoubleVertex V)))
    (hstable : ∀ C ∈ cells, flipped C ∈ cells)
    (hdisj : ∀ C ∈ cells, ∀ D ∈ cells, C ≠ D → Disjoint C D)
    {P Q : Finset V} (hP : P ∈ cells.image project) (hQ : Q ∈ cells.image project) (hne : P ≠ Q) :
    Disjoint P Q := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hQ
  rw [Finset.disjoint_left]
  intro v hvC hvD
  rcases sameOrbit_of_project_intersects cells hstable hdisj hC hD hvC hvD with h | h
  · exact hne (congrArg project h)
  · exact hne ((project_flipped C).symm.trans (congrArg project h))

theorem cell_eq_side_maps (C : Finset (DoubleVertex V)) :
    C = (side C false).map (embedSide false) ∪ (side C true).map (embedSide true) := by
  ext ⟨tag, v⟩
  cases tag <;> simp

omit [Fintype V] [DecidableEq V] in
theorem disjoint_side_maps (S T : Finset V) :
    Disjoint (S.map (embedSide false)) (T.map (embedSide true)) := by
  rw [Finset.disjoint_left]
  intro z hzS hzT
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hzS
  simp at hzT

/-- Lift a shore defined on one of the cell's two side types. -/
def sideLift (C : Finset (DoubleVertex V)) (tag : Bool) (S : Finset ↥(side C tag)) :
    Finset (DoubleVertex V) := S.map ((Function.Embedding.subtype fun v => v ∈ side C tag).trans (embedSide tag))

theorem mem_sideLift_same_iff {C : Finset (DoubleVertex V)} {tag : Bool} {S : Finset ↥(side C tag)} {v : V} :
    (tag, v) ∈ sideLift C tag S ↔ ∃ h : v ∈ side C tag, (⟨v, h⟩ : ↥(side C tag)) ∈ S := by
  simp only [sideLift, Finset.mem_map, Function.Embedding.trans_apply, embedSide_apply,
    Function.Embedding.subtype_apply, Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨u, hu, hv⟩
    obtain ⟨u, huC⟩ := u
    change u = v at hv
    subst u
    exact ⟨huC, hu⟩
  · rintro ⟨h, hS⟩
    exact ⟨⟨v, h⟩, hS, rfl⟩

theorem not_mem_sideLift_of_tag_ne {C : Finset (DoubleVertex V)} {x tag : Bool}
    {S : Finset ↥(side C tag)} {v : V} (hne : x ≠ tag) : (x, v) ∉ sideLift C tag S := by
  rintro h
  obtain ⟨u, _, hEq⟩ := Finset.mem_map.mp h
  exact hne (congrArg Prod.fst hEq).symm

theorem sideLift_subset_cell (C : Finset (DoubleVertex V)) (tag : Bool) (S : Finset ↥(side C tag)) :
    sideLift C tag S ⊆ C := by
  intro z hz
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
  exact mem_side.mp u.property

theorem sideLift_univ (C : Finset (DoubleVertex V)) (tag : Bool) :
    sideLift C tag Finset.univ = (side C tag).map (embedSide tag) := by
  ext ⟨b, v⟩
  rcases eq_or_ne b tag with rfl | hne
  · simp [mem_sideLift_same_iff]
  · rw [iff_of_false (not_mem_sideLift_of_tag_ne hne)]
    intro hv
    obtain ⟨u, _, he⟩ := Finset.mem_map.mp hv
    exact hne (congrArg Prod.fst he).symm

theorem cell_eq_sideLift_univ (C : Finset (DoubleVertex V)) :
    C = sideLift C false Finset.univ ∪ sideLift C true Finset.univ := by
  rw [sideLift_univ, sideLift_univ]
  exact cell_eq_side_maps C

theorem disjoint_sideLift (C : Finset (DoubleVertex V))
    (S : Finset ↥(side C false)) (T : Finset ↥(side C true)) :
    Disjoint (sideLift C false S) (sideLift C true T) := by
  apply Finset.disjoint_left.mpr
  intro z hzS hzT
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hzS
  exact not_mem_sideLift_of_tag_ne Bool.false_ne_true hzT

theorem sideLift_union_card (C : Finset (DoubleVertex V))
    (S : Finset ↥(side C false)) (T : Finset ↥(side C true)) :
    (sideLift C false S ∪ sideLift C true T).card = S.card + T.card := by
  rw [Finset.card_union_of_disjoint (disjoint_sideLift C S T), sideLift, sideLift, Finset.card_map,
    Finset.card_map]

theorem cell_sdiff_sideLift_union (C : Finset (DoubleVertex V))
    (S : Finset ↥(side C false)) (T : Finset ↥(side C true)) :
    C \ (sideLift C false S ∪ sideLift C true T) = sideLift C false Sᶜ ∪ sideLift C true Tᶜ := by
  ext ⟨b, v⟩
  have h₀ (S : Finset ↥(side C false)) : (true, v) ∉ sideLift C false S :=
    not_mem_sideLift_of_tag_ne (Ne.symm Bool.false_ne_true)
  have h₁ (T : Finset ↥(side C true)) : (false, v) ∉ sideLift C true T :=
    not_mem_sideLift_of_tag_ne Bool.false_ne_true
  cases b
  · simp only [Finset.mem_sdiff, Finset.mem_union, h₁, or_false, mem_sideLift_same_iff, mem_compl]
    by_cases hv : (false, v) ∈ C
    · simp [show v ∈ side C false from mem_side.mpr hv, hv]
    · simp [show v ∉ side C false from fun h => hv (mem_side.mp h), hv]
  · simp only [Finset.mem_sdiff, Finset.mem_union, h₀, false_or, mem_sideLift_same_iff, mem_compl]
    by_cases hv : (true, v) ∈ C
    · simp [show v ∈ side C true from mem_side.mpr hv, hv]
    · simp [show v ∉ side C true from fun h => hv (mem_side.mp h), hv]

variable (w : UnitWeight (DoubleVertex V)) (C : Finset (DoubleVertex V))

def cellWeight (a : ↥(side C false)) (b : ↥(side C true)) : ℝ := w.weight (false, a) (true, b)

theorem degreeInto_sideLift (tag : Bool) (S : Finset ↥(side C tag)) (z : DoubleVertex V) :
    w.degreeInto (sideLift C tag S) z = ∑ v ∈ S, w.weight z (tag, v) := by
  simp [UnitWeight.degreeInto, sideLift]

theorem between_sideLift (x y : Bool) (S : Finset ↥(side C x)) (T : Finset ↥(side C y)) :
    w.between (sideLift C x S) (sideLift C y T) = ∑ u ∈ S, ∑ v ∈ T, w.weight (x, u) (y, v) := by
  simp [UnitWeight.between, sideLift, UnitWeight.degreeInto]

theorem cellWeight_degree_left (hzero : ∀ tag u v, w.weight (tag, u) (tag, v) = 0)
    (a : ↥(side C false)) : WeightedCell.degreeLeft (cellWeight w C) a = w.degreeInto C (false, a) := by
  calc
    _ = w.degreeInto (sideLift C false Finset.univ ∪ sideLift C true Finset.univ) (false, a) := by
      rw [w.degreeInto_union (disjoint_sideLift C _ _)]
      simp only [degreeInto_sideLift, hzero, Finset.sum_const_zero, zero_add, WeightedCell.degreeLeft,
        cellWeight]
    _ = _ := congrArg (fun U => w.degreeInto U (false, a.val)) (cell_eq_sideLift_univ C).symm

theorem cellWeight_degree_right (hzero : ∀ tag u v, w.weight (tag, u) (tag, v) = 0)
    (b : ↥(side C true)) : WeightedCell.degreeRight (cellWeight w C) b = w.degreeInto C (true, b) := by
  calc
    _ = w.degreeInto (sideLift C false Finset.univ ∪ sideLift C true Finset.univ) (true, b) := by
      rw [w.degreeInto_union (disjoint_sideLift C _ _)]
      simp only [degreeInto_sideLift, hzero, Finset.sum_const_zero, add_zero, WeightedCell.degreeRight,
        cellWeight]
      apply Finset.sum_congr rfl
      intro a _
      exact w.symm _ _
    _ = _ := congrArg (fun U => w.degreeInto U (true, b.val)) (cell_eq_sideLift_univ C).symm

omit [Fintype V] in
private theorem between_union_left {X Y : Finset (DoubleVertex V)}
    (h : Disjoint X Y) (Z : Finset (DoubleVertex V)) :
    w.between (X ∪ Y) Z = w.between X Z + w.between Y Z :=
  Finset.sum_union h

omit [Fintype V] in
private theorem between_union_right {X Y : Finset (DoubleVertex V)}
    (h : Disjoint X Y) (Z : Finset (DoubleVertex V)) :
    w.between Z (X ∪ Y) = w.between Z X + w.between Z Y := by
  rw [w.between_symm Z, between_union_left w h Z, w.between_symm X, w.between_symm Y]

theorem cellWeight_cutWeight (hzero : ∀ tag u v, w.weight (tag, u) (tag, v) = 0)
    (S : Finset ↥(side C false)) (T : Finset ↥(side C true)) :
    WeightedCell.cutWeight (cellWeight w C) S T =
      w.between (sideLift C false S ∪ sideLift C true T)
        (C \ (sideLift C false S ∪ sideLift C true T)) := by
  rw [cell_sdiff_sideLift_union, between_union_left w (disjoint_sideLift C S T),
    between_union_right w (disjoint_sideLift C Sᶜ Tᶜ),
    between_union_right w (disjoint_sideLift C Sᶜ Tᶜ),
    w.between_symm (sideLift C true T) (sideLift C false Sᶜ)]
  simp only [between_sideLift, hzero, Finset.sum_const_zero, zero_add, add_zero,
    WeightedCell.cutWeight, WeightedCell.sideWeight, cellWeight]

/-- Convert cut and degree conditions in the cover cell to the rectangular
normalized weight matrix used in the local expansion argument. -/
theorem localExpansion_of_coverCell (n D h t : ℝ) (hC : C.Nonempty)
    (hzero : ∀ tag u v, w.weight (tag, u) (tag, v) = 0)
    (hn : 0 < n) (ht : 0 < t) (hD₀ : 0 ≤ D) (hD : D ≤ 2 * n)
    (hh₀ : 0 ≤ h) (hh : h ≤ t * n / 8) (hcard : (Fintype.card V : ℝ) ≤ n)
    (hdegree : ∀ z ∈ C, D - h ≤ w.degreeInto C z ∧ w.degreeInto C z ≤ D)
    (hc : ∀ U ⊆ C, n / 40 ≤ (U.card : ℝ) → n / 40 ≤ ((C \ U).card : ℝ) →
      t * n ^ 2 / 2 ≤ w.between U (C \ U))
    (hnear : (t / 16) * n ≤ D - h - n / 40)
    (hseed : n / 40 ≤ D - h - (t / 32) * n) :
    WeightedCell.LocalExpansion (cellWeight w C) n D h t := by
  have hsmall : n / 40 ≤ D - h := by
    have hpos : 0 ≤ (t / 32) * n := by positivity
    linarith only [hseed, hpos]
  have hL (a : ↥(side C false)) : D - h ≤ WeightedCell.degreeLeft (cellWeight w C) a ∧
      WeightedCell.degreeLeft (cellWeight w C) a ≤ D := by
    rw [cellWeight_degree_left w C hzero]
    exact hdegree _ (mem_side.mp a.property)
  have hR (b : ↥(side C true)) : D - h ≤ WeightedCell.degreeRight (cellWeight w C) b ∧
      WeightedCell.degreeRight (cellWeight w C) b ≤ D := by
    rw [cellWeight_degree_right w C hzero]
    exact hdegree _ (mem_side.mp b.property)
  have hleft_from_right (b : ↥(side C true)) : n / 40 ≤ (Fintype.card ↥(side C false) : ℝ) := by
    have hsum : WeightedCell.degreeRight (cellWeight w C) b ≤ (Fintype.card ↥(side C false) : ℝ) := by
      simpa only [WeightedCell.degreeRight, cellWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] using
        (Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset ↥(side C false))) =>
          w.at_most_one (false, a) (true, b)))
    exact hsmall.trans ((hR b).1.trans hsum)
  have hright_from_left (a : ↥(side C false)) : n / 40 ≤ (Fintype.card ↥(side C true) : ℝ) := by
    have hsum : WeightedCell.degreeLeft (cellWeight w C) a ≤ (Fintype.card ↥(side C true) : ℝ) := by
      simpa only [WeightedCell.degreeLeft, cellWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] using
        (Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset ↥(side C true))) =>
          w.at_most_one (false, a) (true, b)))
    exact hsmall.trans ((hL a).1.trans hsum)
  have lower (tag : Bool) : n / 40 ≤ (Fintype.card ↥(side C tag) : ℝ) := by
    obtain ⟨⟨c, v⟩, hv⟩ := hC
    have hnp : 0 < n / 40 := by positivity
    cases c with
    | false =>
      have hr := hright_from_left ⟨v, mem_side.mpr hv⟩
      have hpos : 0 < Fintype.card ↥(side C true) := by exact_mod_cast hnp.trans_le hr
      obtain ⟨b⟩ := Fintype.card_pos_iff.mp hpos
      cases tag
      · exact hleft_from_right b
      · exact hr
    | true =>
      have hl := hleft_from_right ⟨v, mem_side.mpr hv⟩
      have hpos : 0 < Fintype.card ↥(side C false) := by exact_mod_cast hnp.trans_le hl
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
      cases tag
      · exact hl
      · exact hright_from_left a
  have upper (tag : Bool) : (Fintype.card ↥(side C tag) : ℝ) ≤ n := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans hcard
  refine {
    n_pos := hn, t_pos := ht, D_nonneg := hD₀, D_le := hD, h_nonneg := hh₀, h_le := hh
    card_left_le := upper false, card_right_le := upper true
    card_left_ge := lower false, card_right_ge := lower true
    weight_le := fun _ _ => w.at_most_one _ _
    left_degree := hL, right_degree := hR, near_full := hnear, seed_size := hseed, dense_cut := ?_
  }
  intro S T h₁ h₂
  rw [cellWeight_cutWeight w C hzero]
  apply hc _ (Finset.union_subset (sideLift_subset_cell C false S) (sideLift_subset_cell C true T))
  · simpa only [sideLift_union_card, Nat.cast_add] using h₁
  · simpa only [cell_sdiff_sideLift_union, sideLift_union_card, Nat.cast_add] using h₂

omit [Fintype V] [DecidableEq V] in
/-- Turn equality of vertex sets into the canonical subtype equivalence. -/
def equalSetEquiv {S T : Finset V} (h : S = T) : ↥S ≃ ↥T where
  toFun u := ⟨u.val, h ▸ u.property⟩
  invFun u := ⟨u.val, h.symm ▸ u.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem equalSetEquiv_val {S T : Finset V} (h : S = T) (u : ↥S) :
    (equalSetEquiv h u).val = u.val := rfl

def ordinaryCoverEquiv (hC : flipped C = C) :
    (↥(side C false) ⊕ ↥(side C true)) ≃ Bool × ↥(project C) where
  toFun
    | .inl a => (false, equalSetEquiv (side_eq_project_of_invariant hC false) a)
    | .inr b => (true, equalSetEquiv (side_eq_project_of_invariant hC true) b)
  invFun
    | (false, a) => .inl ((equalSetEquiv (side_eq_project_of_invariant hC false)).symm a)
    | (true, b) => .inr ((equalSetEquiv (side_eq_project_of_invariant hC true)).symm b)
  left_inv u := by cases u <;> rfl
  right_inv u := by obtain ⟨tag, u⟩ := u; cases tag <;> rfl

variable {E : Type} [Fintype E] [DecidableEq E] (G : Multigraph V E)

omit [DecidableEq E] in
theorem doubleCover_same_side_zero {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (tag : Bool) (u v : V) : (G.doubleCover hμ hcap).weight (tag, u) (tag, v) = 0 := by cases tag <;> rfl

omit [DecidableEq E] in
theorem cellWeight_doubleCover {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (a : ↥(side C false)) (b : ↥(side C true)) :
    cellWeight (G.doubleCover hμ hcap) C a b = (G.multiplicity a.val b.val : ℝ) / μ := rfl

theorem ordinaryCoverEquiv_respects {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (hC : flipped C = C) {β : ℝ} (hβ : 0 < β)
    (x y : ↥(side C false) ⊕ ↥(side C true)) :
    WeightedCell.heavyAdj (cellWeight (G.doubleCover hμ hcap) C) β x y ↔
      liftedAdj ((G.induce (project C)).heavyAdj β μ) (ordinaryCoverEquiv C hC x) (ordinaryCoverEquiv C hC y) := by
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hiff (u v : ↥(project C)) : β ≤ (G.multiplicity u.val v.val : ℝ) / μ ↔
      (G.induce (project C)).heavyAdj β μ u v := by
    rw [le_div_iff₀ hμ', Multigraph.heavyAdj, G.induce_multiplicity]
    constructor
    · intro h
      refine ⟨?_, h⟩
      intro heq
      subst v
      simp only [G.multiplicity_self, Nat.cast_zero] at h
      exact (not_le_of_gt (mul_pos hβ hμ')) h
    · exact And.right
  rcases x with x | x <;> rcases y with y | y
  · simp [WeightedCell.heavyAdj, ordinaryCoverEquiv, liftedAdj]
  · have hh := hiff (equalSetEquiv (side_eq_project_of_invariant hC false) x)
      (equalSetEquiv (side_eq_project_of_invariant hC true) y)
    exact ⟨fun h => ⟨Bool.false_ne_true, hh.mp h⟩, fun h => hh.mpr h.2⟩
  · have hh := hiff (equalSetEquiv (side_eq_project_of_invariant hC true) x)
      (equalSetEquiv (side_eq_project_of_invariant hC false) y)
    change β ≤ (G.multiplicity y.val x.val : ℝ) / μ ↔ _
    rw [G.multiplicity_comm y.val x.val]
    exact ⟨fun h => ⟨Ne.symm Bool.false_ne_true, hh.mp h⟩, fun h => hh.mpr h.2⟩
  · simp [WeightedCell.heavyAdj, ordinaryCoverEquiv, liftedAdj]

/-- Fixing the starting copy gives the same number of odd walks in a fixed
cover cell and its ordinary projected multigraph. -/
theorem ordinary_walkCount {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (hC : flipped C = C) {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : Odd L)
    (a : ↥(side C false)) (b : ↥(side C true)) :
    walkCount (WeightedCell.heavyAdj (cellWeight (G.doubleCover hμ hcap) C) β) (Sum.inl a) L (Sum.inr b) =
      walkCount ((G.induce (project C)).heavyAdj β μ)
        (equalSetEquiv (side_eq_project_of_invariant hC false) a) L
        (equalSetEquiv (side_eq_project_of_invariant hC true) b) := by
  rw [walkCount_eq_of_equiv _ _ (ordinaryCoverEquiv C hC) (ordinaryCoverEquiv_respects C G hμ hcap hC hβ)]
  have h := lifted_walkCount ((G.induce (project C)).heavyAdj β μ)
    (equalSetEquiv (side_eq_project_of_invariant hC false) a) L
    (equalSetEquiv (side_eq_project_of_invariant hC true) b)
  rw [alternatingSide_eq_true_of_odd hL] at h
  exact h

theorem ordinary_degree {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (hC : flipped C = C) (a : ↥(side C false)) :
    ((G.induce (project C)).degree (equalSetEquiv (side_eq_project_of_invariant hC false) a) : ℝ) / μ =
      (G.doubleCover hμ hcap).degreeInto C (false, a) := by
  rw [← cellWeight_degree_left _ C (doubleCover_same_side_zero G hμ hcap) a,
    Multigraph.degree_eq_sum_multiplicity, Nat.cast_sum, WeightedCell.degreeLeft]
  simp_rw [cellWeight_doubleCover, G.induce_multiplicity, equalSetEquiv_val]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  apply congrArg (fun q : ℝ => q * (μ : ℝ)⁻¹)
  exact Fintype.sum_equiv (equalSetEquiv (side_eq_project_of_invariant hC true)).symm _ _ (fun u => rfl)

def bipartiteValue : (↥(side C false) ⊕ ↥(side C true)) → V := Sum.elim Subtype.val Subtype.val

def bipartiteVertex (v : V) (hv : v ∈ side C false ∨ v ∈ side C true) :
    ↥(side C false) ⊕ ↥(side C true) :=
  if hl : v ∈ side C false then .inl ⟨v, hl⟩ else .inr ⟨v, hv.resolve_left hl⟩

@[simp] theorem bipartiteValue_vertex (v : V) (hv : v ∈ side C false ∨ v ∈ side C true) :
    bipartiteValue C (bipartiteVertex C v hv) = v := by
  unfold bipartiteValue bipartiteVertex
  split <;> rfl

@[simp] theorem bipartiteVertex_left (v : V) (hv : v ∈ side C false ∨ v ∈ side C true)
    (hl : v ∈ side C false) : bipartiteVertex C v hv = Sum.inl ⟨v, hl⟩ := dif_pos hl

@[simp] theorem bipartiteVertex_right (v : V) (hv : v ∈ side C false ∨ v ∈ side C true)
    (hr : v ∈ side C true) (hd : Disjoint (side C false) (side C true)) :
    bipartiteVertex C v hv = Sum.inr ⟨v, hr⟩ := dif_neg (fun hl => Finset.disjoint_left.mp hd hl hr)

abbrev BipartiteCopies := ↥(G.betweenEdges (side C false) (side C true))

omit [DecidableEq E] in
/-- The projected bipartite block retains exactly the original copies
connecting its designated disjoint sides. -/
def bipartiteBlock : Multigraph (↥(side C false) ⊕ ↥(side C true)) (BipartiteCopies C G) where
  tail e := bipartiteVertex C (G.tail e) ((G.mem_betweenEdges.mp e.property).elim
    (Or.inl ∘ And.left) (Or.inr ∘ And.left))
  head e := bipartiteVertex C (G.head e) ((G.mem_betweenEdges.mp e.property).elim
    (Or.inr ∘ And.right) (Or.inl ∘ And.right))
  loopless e h := G.loopless e (by simpa using congrArg (bipartiteValue C) h)

omit [DecidableEq E] in
theorem bipartiteBlock_tail_value (e : BipartiteCopies C G) :
    bipartiteValue C ((bipartiteBlock C G).tail e) = G.tail e := by simp [bipartiteBlock]

omit [DecidableEq E] in
theorem bipartiteBlock_head_value (e : BipartiteCopies C G) :
    bipartiteValue C ((bipartiteBlock C G).head e) = G.head e := by simp [bipartiteBlock]

theorem bipartiteValue_injective (hd : Disjoint (side C false) (side C true)) :
    Function.Injective (bipartiteValue C) := by
  rintro (a | b) (u | v) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · change a.val = v.val at h
    exact (Finset.disjoint_left.mp hd a.property (h.symm ▸ v.property)).elim
  · change b.val = u.val at h
    exact (Finset.disjoint_left.mp hd u.property (h ▸ b.property)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

omit [DecidableEq E] in
def bipartiteBlockEmbedding (hd : Disjoint (side C false) (side C true)) : (bipartiteBlock C G).Embedding G where
  vertex := ⟨bipartiteValue C, bipartiteValue_injective C hd⟩
  edge := Function.Embedding.subtype _
  tail_eq e := (bipartiteBlock_tail_value C G e).symm
  head_eq e := (bipartiteBlock_head_value C G e).symm

omit [DecidableEq E] in
theorem bipartiteBlock_hasEndpoints_iff (hd : Disjoint (side C false) (side C true))
    (x y : ↥(side C false) ⊕ ↥(side C true)) (e : BipartiteCopies C G) :
    (bipartiteBlock C G).HasEndpoints x y e ↔ G.HasEndpoints (bipartiteValue C x) (bipartiteValue C y) e := by
  unfold Multigraph.HasEndpoints
  rw [← bipartiteBlock_tail_value C G e, ← bipartiteBlock_head_value C G e]
  simp only [(bipartiteValue_injective C hd).eq_iff]

omit [DecidableEq E] in
private theorem bipartiteBlock_multiplicity_as_restriction (hd : Disjoint (side C false) (side C true))
    (x y : ↥(side C false) ⊕ ↥(side C true)) :
    (bipartiteBlock C G).multiplicity x y =
      (G.onEdges (G.betweenEdges (side C false) (side C true))).multiplicity (bipartiteValue C x) (bipartiteValue C y) := by
  unfold Multigraph.multiplicity Multigraph.edgesBetween
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e _
  exact bipartiteBlock_hasEndpoints_iff C G hd x y e

theorem bipartiteBlock_multiplicity_cross (hd : Disjoint (side C false) (side C true))
    (a : ↥(side C false)) (b : ↥(side C true)) :
    (bipartiteBlock C G).multiplicity (Sum.inl a) (Sum.inr b) = G.multiplicity a.val b.val := by
  rw [bipartiteBlock_multiplicity_as_restriction C G hd, G.onEdges_multiplicity]
  change (G.edgesBetween a.val b.val ∩ G.betweenEdges (side C false) (side C true)).card = _
  rw [Finset.inter_eq_left.mpr]
  · rfl
  · intro e he
    apply G.mem_betweenEdges.mpr
    rcases G.mem_edgesBetween.mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact Or.inl ⟨ht ▸ a.property, hh ▸ b.property⟩
    · exact Or.inr ⟨ht ▸ b.property, hh ▸ a.property⟩

private theorem bipartiteBlock_multiplicity_same (hd : Disjoint (side C false) (side C true)) (tag : Bool)
    (a b : ↥(side C tag)) :
    ((G.onEdges (G.betweenEdges (side C false) (side C true))).multiplicity a.val b.val) = 0 := by
  rw [G.onEdges_multiplicity, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he₁, he₂⟩ := Finset.mem_inter.mp he
  have htail : G.tail e ∈ side C tag := by
    rcases G.mem_edgesBetween.mp he₁ with ⟨ht, _⟩ | ⟨ht, _⟩
    · exact ht ▸ a.property
    · exact ht ▸ b.property
  have hhead : G.head e ∈ side C tag := by
    rcases G.mem_edgesBetween.mp he₁ with ⟨_, hh⟩ | ⟨_, hh⟩
    · exact hh ▸ b.property
    · exact hh ▸ a.property
  rcases G.mem_betweenEdges.mp he₂ with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases tag
  · exact Finset.disjoint_left.mp hd hhead hr
  · exact Finset.disjoint_left.mp hd hl htail
  · exact Finset.disjoint_left.mp hd htail hr
  · exact Finset.disjoint_left.mp hd hl hhead

theorem bipartiteBlock_multiplicity_left (hd : Disjoint (side C false) (side C true))
    (a b : ↥(side C false)) : (bipartiteBlock C G).multiplicity (Sum.inl a) (Sum.inl b) = 0 :=
  (bipartiteBlock_multiplicity_as_restriction C G hd _ _).trans (bipartiteBlock_multiplicity_same C G hd false a b)

theorem bipartiteBlock_multiplicity_right (hd : Disjoint (side C false) (side C true))
    (a b : ↥(side C true)) : (bipartiteBlock C G).multiplicity (Sum.inr a) (Sum.inr b) = 0 :=
  (bipartiteBlock_multiplicity_as_restriction C G hd _ _).trans (bipartiteBlock_multiplicity_same C G hd true a b)

theorem bipartite_degree_left {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (hd : Disjoint (side C false) (side C true)) (a : ↥(side C false)) :
    ((bipartiteBlock C G).degree (Sum.inl a) : ℝ) / μ = (G.doubleCover hμ hcap).degreeInto C (false, a) := by
  rw [← cellWeight_degree_left _ C (doubleCover_same_side_zero G hμ hcap) a,
    Multigraph.degree_eq_sum_multiplicity, Fintype.sum_sum_type]
  simp_rw [bipartiteBlock_multiplicity_left C G hd, bipartiteBlock_multiplicity_cross C G hd]
  simp only [Finset.sum_const_zero, zero_add]
  rw [Nat.cast_sum, WeightedCell.degreeLeft]
  simp_rw [cellWeight_doubleCover, div_eq_mul_inv, ← Finset.sum_mul]

theorem bipartite_degree_right {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (hd : Disjoint (side C false) (side C true)) (b : ↥(side C true)) :
    ((bipartiteBlock C G).degree (Sum.inr b) : ℝ) / μ = (G.doubleCover hμ hcap).degreeInto C (true, b) := by
  rw [← cellWeight_degree_right _ C (doubleCover_same_side_zero G hμ hcap) b,
    Multigraph.degree_eq_sum_multiplicity, Fintype.sum_sum_type]
  simp_rw [bipartiteBlock_multiplicity_right C G hd,
    (bipartiteBlock C G).multiplicity_comm (Sum.inr b), bipartiteBlock_multiplicity_cross C G hd]
  simp only [Finset.sum_const_zero, add_zero]
  rw [Nat.cast_sum, WeightedCell.degreeRight]
  simp_rw [cellWeight_doubleCover, div_eq_mul_inv, ← Finset.sum_mul]

theorem bipartiteBlock_heavyAdj {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (hd : Disjoint (side C false) (side C true)) {β : ℝ} (hβ : 0 < β)
    (x y : ↥(side C false) ⊕ ↥(side C true)) :
    WeightedCell.heavyAdj (cellWeight (G.doubleCover hμ hcap) C) β x y ↔
      (bipartiteBlock C G).heavyAdj β μ x y := by
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hβμ : ¬ β * (μ : ℝ) ≤ 0 := not_le_of_gt (mul_pos hβ hμ')
  rcases x with x | x <;> rcases y with y | y
  · simp [WeightedCell.heavyAdj, Multigraph.heavyAdj, bipartiteBlock_multiplicity_left C G hd, hβμ]
  · rw [Multigraph.heavyAdj, bipartiteBlock_multiplicity_cross C G hd]
    change β ≤ (G.multiplicity x.val y.val : ℝ) / μ ↔ _
    rw [le_div_iff₀ hμ']
    exact ⟨fun h => ⟨Sum.inl_ne_inr, h⟩, fun h => h.2⟩
  · rw [Multigraph.heavyAdj, (bipartiteBlock C G).multiplicity_comm,
      bipartiteBlock_multiplicity_cross C G hd]
    change β ≤ (G.multiplicity y.val x.val : ℝ) / μ ↔ _
    rw [le_div_iff₀ hμ']
    exact ⟨fun h => ⟨Sum.inr_ne_inl, h⟩, fun h => h.2⟩
  · simp [WeightedCell.heavyAdj, Multigraph.heavyAdj, bipartiteBlock_multiplicity_right C G hd, hβμ]

theorem bipartite_walkCount {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
    (hd : Disjoint (side C false) (side C true)) {β : ℝ} (hβ : 0 < β) (L : ℕ)
    (x y : ↥(side C false) ⊕ ↥(side C true)) :
    walkCount (WeightedCell.heavyAdj (cellWeight (G.doubleCover hμ hcap) C) β) x L y =
      walkCount ((bipartiteBlock C G).heavyAdj β μ) x L y :=
  walkCount_eq_of_equiv _ _ (Equiv.refl _) (bipartiteBlock_heavyAdj C G hμ hcap hd hβ) x L y

def bipartiteLeft : Finset (↥(side C false) ⊕ ↥(side C true)) :=
  Finset.univ.map Function.Embedding.inl

@[simp] theorem bipartiteLeft_inl (a : ↥(side C false)) : Sum.inl a ∈ bipartiteLeft C := by
  simp [bipartiteLeft]

@[simp] theorem bipartiteLeft_not_inr (b : ↥(side C true)) : Sum.inr b ∉ bipartiteLeft C := by
  simp [bipartiteLeft]

theorem bipartiteBlock_respects (hd : Disjoint (side C false) (side C true)) :
    (PaletteGeometry.bipartite (bipartiteLeft C)).respects (bipartiteBlock C G).simpleSupport.Adj := by
  rintro (a | b) (u | v) hedge
  · change 0 < (bipartiteBlock C G).multiplicity (Sum.inl a) (Sum.inl u) at hedge
    simp [bipartiteBlock_multiplicity_left C G hd] at hedge
  · simp
  · simp
  · change 0 < (bipartiteBlock C G).multiplicity (Sum.inr b) (Sum.inr v) at hedge
    simp [bipartiteBlock_multiplicity_right C G hd] at hedge

@[simp] theorem bipartiteLeft_card : (bipartiteLeft C).card = Fintype.card ↥(side C false) := by
  rw [bipartiteLeft, Finset.card_map, Finset.card_univ]

theorem bipartiteLeft_compl : (bipartiteLeft C)ᶜ =
    (Finset.univ : Finset ↥(side C true)).map Function.Embedding.inr := by
  ext z
  cases z <;> simp

@[simp] theorem bipartiteLeft_compl_card : ((bipartiteLeft C)ᶜ).card = Fintype.card ↥(side C true) := by
  rw [bipartiteLeft_compl, Finset.card_map, Finset.card_univ]

section WalkBounds

variable {n D h t : ℝ} {μ : ℕ} (hμ : 0 < μ) (hcap : G.maxMultiplicity ≤ μ)
variable (K : WeightedCell.LocalExpansion (cellWeight (G.doubleCover hμ hcap) C) n D h t)

include K

theorem ordinary_many_odd_walks (hC : flipped C = C) (u v : ↥(project C)) (k : ℕ)
    (hkEven : Even k) (hk : 8 / t ≤ (k : ℝ)) :
    ((t / 32) * n) ^ k ≤ (walkCount ((G.induce (project C)).heavyAdj (t / 32) μ) u (k + 1) v : ℝ) := by
  let e₀ := equalSetEquiv (side_eq_project_of_invariant hC false)
  let e₁ := equalSetEquiv (side_eq_project_of_invariant hC true)
  have hβ : 0 < t / 32 := by have := K.t_pos; positivity
  have hodd : Odd (k + 1) := hkEven.add_odd odd_one
  have hw := K.many_odd_walks (e₀.symm u) (e₁.symm v) k hkEven hk
  rw [ordinary_walkCount C G hμ hcap hC hβ hodd] at hw
  change _ ≤ (walkCount _ (e₀ (e₀.symm u)) (k + 1) (e₁ (e₁.symm v)) : ℝ) at hw
  simpa only [Equiv.apply_symm_apply] using hw

theorem bipartite_many_odd_walks (hd : Disjoint (side C false) (side C true))
    (u : ↥(side C false)) (v : ↥(side C true)) (k : ℕ) (hkEven : Even k) (hk : 8 / t ≤ (k : ℝ)) :
    ((t / 32) * n) ^ k ≤ (walkCount ((bipartiteBlock C G).heavyAdj (t / 32) μ) (Sum.inl u) (k + 1) (Sum.inr v) : ℝ) := by
  have hβ : 0 < t / 32 := by have := K.t_pos; positivity
  rw [← bipartite_walkCount C G hμ hcap hd hβ]
  exact K.many_odd_walks u v k hkEven hk

/-- The projected ordinary block fulfills the prescribed-palette walk condition. -/
theorem ordinary_hasWalks (hC : flipped C = C) (k : ℕ) (hkEven : Even k) (hk : 8 / t ≤ (k : ℝ)) :
    (PaletteGeometry.ordinary (V := ↥(project C))).hasWalks ((G.induce (project C)).heavyAdj (t / 32) μ)
      ((t / 32) ^ k) (k + 1) := by
  have hSize : (Fintype.card ↥(project C) : ℝ) ≤ n := by
    rw [← Fintype.card_congr (equalSetEquiv (side_eq_project_of_invariant hC false))]
    exact K.card_left_le
  intro u v _
  simp only [PaletteGeometry.scale, Nat.add_sub_cancel]
  rw [← mul_pow]
  have hβ : 0 ≤ t / 32 := by have := K.t_pos; positivity
  exact (pow_le_pow_left₀ (mul_nonneg hβ (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hSize hβ) _).trans (ordinary_many_odd_walks C G hμ hcap K hC u v k hkEven hk)

/-- The projected bipartite block fulfills the palette walk condition across its sides. -/
theorem bipartite_hasWalks (hd : Disjoint (side C false) (side C true)) (k : ℕ)
    (hkEven : Even k) (hk : 8 / t ≤ (k : ℝ)) :
    (PaletteGeometry.bipartite (bipartiteLeft C)).hasWalks ((bipartiteBlock C G).heavyAdj (t / 32) μ)
      ((t / 32) ^ k) (k + 1) := by
  have hSize : ((max (bipartiteLeft C).card ((bipartiteLeft C)ᶜ).card : ℕ) : ℝ) ≤ n := by
    rw [bipartiteLeft_card, bipartiteLeft_compl_card, Nat.cast_max]
    exact max_le K.card_left_le K.card_right_le
  rintro (u | u) (v | v) hadm
  · simp [PaletteGeometry.admissible] at hadm
  · simp only [PaletteGeometry.scale, Nat.add_sub_cancel]
    rw [← mul_pow]
    have hβ : 0 ≤ t / 32 := by have := K.t_pos; positivity
    exact (pow_le_pow_left₀ (mul_nonneg hβ (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hSize hβ) _).trans
      (bipartite_many_odd_walks C G hμ hcap K hd u v k hkEven hk)
  · simp [PaletteGeometry.admissible] at hadm
  · simp [PaletteGeometry.admissible] at hadm

end WalkBounds

end Stiebitz.CoverCell
