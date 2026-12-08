import StiebitzOverfull.PalettePathCounting
import StiebitzOverfull.PaletteInterfaces
import StiebitzOverfull.AxiomAudit

/-! The actual fixed-endpoint paths and pair influences used to choose the layers. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.PalettePathCounting

variable {V : Type} {n : ℕ}

/-- The vertex at a position of a walk specified by its two endpoints and its
ordered tuple of internal vertices. -/
def pathVertex (x y : V) (f : Fin n → V) : Fin (n + 2) → V :=
  Fin.snoc (Fin.cons x f) y

@[simp] theorem pathVertex_zero (x y : V) (f : Fin n → V) :
    pathVertex x y f 0 = x := by simp [pathVertex]

@[simp] theorem pathVertex_last (x y : V) (f : Fin n → V) :
    pathVertex x y f (Fin.last (n + 1)) = y := by simp [pathVertex]

@[simp] theorem pathVertex_internal (x y : V) (f : Fin n → V) (i : Fin n) :
    pathVertex x y f i.succ.castSucc = f i := by
  rw [pathVertex, Fin.snoc_castSucc, Fin.cons_succ]

/-- Unordered pairs are the independent coordinates in the layer allocation. -/
def pathEdge (x y : V) (f : Fin n → V) (i : Fin (n + 1)) : Sym2 V :=
  s(pathVertex x y f i.castSucc, pathVertex x y f i.succ)

noncomputable def pathBundles (x y : V) (f : Fin n → V) : Finset (Sym2 V) :=
  univ.image (pathEdge x y f)

/-- The internal vertices are distinct and avoid both endpoints. Equal
endpoints are permitted, for a simple closed walk. -/
def InternalSimple (x y : V) (f : Fin n → V) : Prop :=
  Function.Injective f ∧ ∀ i, f i ≠ x ∧ f i ≠ y

theorem internal_position_exists (a : Fin (n + 2)) (ha₁ : 0 < a.val) (ha₂ : a.val < n + 1) :
    ∃ i : Fin n, i.succ.castSucc = a :=
  ⟨⟨a.val - 1, by omega⟩, Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)⟩

theorem pathVertex_eq_internal_position {x y : V} {f : Fin n → V}
    (hf : InternalSimple x y f) {i : Fin n} {a : Fin (n + 2)}
    (h : pathVertex x y f i.succ.castSucc = pathVertex x y f a) : i.succ.castSucc = a := by
  rw [pathVertex_internal] at h
  by_cases h0 : a.val = 0
  · have ha : a = 0 := Fin.ext h0
    subst a
    exact ((hf.2 i).1 (h.trans (pathVertex_zero x y f))).elim
  by_cases hlast : a.val = n + 1
  · have ha : a = Fin.last (n + 1) := Fin.ext hlast
    subst a
    exact ((hf.2 i).2 (h.trans (pathVertex_last x y f))).elim
  obtain ⟨j, rfl⟩ := internal_position_exists a (by omega) (by omega)
  rw [pathVertex_internal] at h
  rw [hf.1 h]

private theorem pathVertex_eq_positions {x y : V} {f : Fin n → V}
    (hf : InternalSimple x y f) {a b : Fin (n + 2)}
    (h : pathVertex x y f a = pathVertex x y f b) :
    a.val = b.val ∨ (a.val = 0 ∧ b.val = n + 1) ∨ (a.val = n + 1 ∧ b.val = 0) := by
  by_cases ha : 0 < a.val ∧ a.val < n + 1
  · obtain ⟨i, rfl⟩ := internal_position_exists a ha.1 ha.2
    exact Or.inl (congrArg Fin.val (pathVertex_eq_internal_position hf h))
  by_cases hb : 0 < b.val ∧ b.val < n + 1
  · obtain ⟨j, rfl⟩ := internal_position_exists b hb.1 hb.2
    exact Or.inl (congrArg Fin.val (pathVertex_eq_internal_position hf h.symm).symm)
  have := a.isLt
  have := b.isLt
  omega

theorem pathEdge_injective {x y : V} {f : Fin n → V}
    (hn : 2 ≤ n) (hf : InternalSimple x y f) : Function.Injective (pathEdge x y f) := by
  intro i j h
  apply Fin.ext
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hp := pathVertex_eq_positions hf h₁
    simpa only [Fin.val_castSucc, show ¬ i.val = n + 1 from Nat.ne_of_lt i.isLt,
      show ¬ j.val = n + 1 from Nat.ne_of_lt j.isLt, and_false, false_and, or_false] using hp
  · have hp := pathVertex_eq_positions hf h₁
    have hq := pathVertex_eq_positions hf h₂
    simp only [Fin.val_castSucc, Fin.val_succ] at hp hq
    have := i.isLt
    have := j.isLt
    omega

theorem card_pathBundles_le (x y : V) (f : Fin n → V) :
    (pathBundles x y f).card ≤ n + 1 := by
  simpa [pathBundles] using
    (Finset.card_image_le (s := (univ : Finset (Fin (n + 1)))) (f := pathEdge x y f))

theorem card_pathBundles {x y : V} {f : Fin n → V} (hn : 2 ≤ n)
    (hf : InternalSimple x y f) :
    (pathBundles x y f).card = n + 1 := by
  simp [pathBundles, card_image_of_injective _ (pathEdge_injective hn hf)]

/-- At a fixed length, adjacency is tested on each successive pair. -/
def IsSupportWalk (Adj : V → V → Prop) (x y : V) (f : Fin n → V) : Prop :=
  ∀ i : Fin (n + 1), Adj (pathVertex x y f i.castSucc) (pathVertex x y f i.succ)

private theorem pathVertex_append_internal (x z y : V) (f : Fin n → V) (j : Fin (n + 2)) :
    pathVertex x y (Fin.snoc f z) j.castSucc = pathVertex x z f j := by
  rw [pathVertex, Fin.snoc_castSucc, Fin.cons_snoc_eq_snoc_cons]
  rfl

theorem isSupportWalk_snoc (Adj : V → V → Prop) (x z y : V) (f : Fin n → V) :
    IsSupportWalk Adj x y (Fin.snoc f z) ↔ IsSupportWalk Adj x z f ∧ Adj z y := by
  unfold IsSupportWalk
  rw [Fin.forall_fin_succ']
  apply and_congr
  · apply forall_congr'
    intro i
    rw [show i.castSucc.succ = i.succ.castSucc from rfl, pathVertex_append_internal, pathVertex_append_internal]
  · rw [pathVertex_append_internal, pathVertex_last,
      show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl, pathVertex_last]

variable [Fintype V]

noncomputable def walkSequences (Adj : V → V → Prop) (x y : V) (n : ℕ) :
    Finset (Fin n → V) := univ.filter (IsSupportWalk Adj x y)

noncomputable def simplePaths (Adj : V → V → Prop) (x y : V) (n : ℕ) :
    Finset (Fin n → V) := (walkSequences Adj x y n).filter (InternalSimple x y)

@[simp] theorem mem_walkSequences {Adj : V → V → Prop} {x y : V} {f : Fin n → V} :
    f ∈ walkSequences Adj x y n ↔ IsSupportWalk Adj x y f := by simp [walkSequences]

@[simp] theorem mem_simplePaths {Adj : V → V → Prop} {x y : V} {f : Fin n → V} :
    f ∈ simplePaths Adj x y n ↔ IsSupportWalk Adj x y f ∧ InternalSimple x y f := by
  simp [simplePaths]

/-- The tuples and the direct recurrence in the palette hypotheses count the
same walks with the same orientation. -/
theorem card_walkSequences [DecidableEq V] (Adj : V → V → Prop) [DecidableRel Adj]
    (x y : V) (n : ℕ) : (walkSequences Adj x y n).card = walkCount Adj x (n + 1) y := by
  classical
  induction n generalizing y with
  | zero =>
    have hpath (f : Fin 0 → V) : IsSupportWalk Adj x y f ↔ Adj x y := by
      unfold IsSupportWalk
      rw [Fin.forall_fin_one]
      change Adj (pathVertex x y f 0) (pathVertex x y f (Fin.last 1)) ↔ Adj x y
      rw [pathVertex_zero, pathVertex_last]
    have heq : walkSequences Adj x y 0 = if Adj x y then univ else ∅ := by
      ext f
      by_cases h : Adj x y <;> simp [hpath, h, Subsingleton.elim f default]
    rw [heq, walkCount_succ]
    by_cases h : Adj x y
    · rw [if_pos h]
      rw [show (∑ w : V, if Adj w y then walkCount Adj x 0 w else 0) = 1 by
        calc
          _ = ∑ w : V, if x = w then (1 : ℕ) else 0 := by
            apply sum_congr rfl
            intro w _
            by_cases h' : x = w
            · subst w; simp [h]
            · simp [h']
          _ = 1 := by
            rw [sum_eq_single x]
            · simp
            · intro w _ hne
              simp [hne.symm]
            · exact fun hno => (hno (mem_univ x)).elim]
      simp only [card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    · rw [if_neg h]
      symm
      apply sum_eq_zero
      intro w _
      by_cases h' : x = w
      · subst w; simp [h]
      · simp [h']
  | succ n ih =>
    let W := walkSequences Adj x y (n + 1)
    let snoc (z : V) : (Fin n → V) ↪ (Fin (n + 1) → V) :=
      ⟨fun f => Fin.snoc f z, fun _ _ h => by simpa using congrArg Fin.init h⟩
    have hpartition : W.card = ∑ z : V, (W.filter (fun f => f (Fin.last n) = z)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    have hfiber (z : V) : (W.filter (fun f => f (Fin.last n) = z)).card =
        if Adj z y then (walkSequences Adj x z n).card else 0 := by
      have hactual : W.filter (fun f => f (Fin.last n) = z) =
          if Adj z y then (walkSequences Adj x z n).map (snoc z) else ∅ := by
        ext f
        rw [mem_filter]
        by_cases hzy : Adj z y
        · rw [if_pos hzy, mem_map]
          constructor
          · rintro ⟨hf, hlast⟩
            have eq : Fin.snoc (Fin.init f) z = f := by rw [← hlast, Fin.snoc_init_self]
            have hw := mem_walkSequences.mp hf
            rw [← eq] at hw
            exact ⟨Fin.init f, mem_walkSequences.mpr ((isSupportWalk_snoc Adj x z y _).mp hw).1, eq⟩
          · rintro ⟨g, hg, rfl⟩
            exact ⟨mem_walkSequences.mpr ((isSupportWalk_snoc Adj x z y _).mpr
              ⟨mem_walkSequences.mp hg, hzy⟩), by
                change Fin.snoc (α := fun _ : Fin (n + 1) => V) g z (Fin.last n) = z
                simp⟩
        · rw [if_neg hzy]
          simp only [notMem_empty]
          refine ⟨?_, False.elim⟩
          rintro ⟨hf, hlast⟩
          have eq : Fin.snoc (Fin.init f) z = f := by rw [← hlast, Fin.snoc_init_self]
          have hw := mem_walkSequences.mp hf
          rw [← eq] at hw
          exact hzy ((isSupportWalk_snoc Adj x z y _).mp hw).2
      rw [hactual]
      by_cases h : Adj z y <;> simp [h]
    change W.card = _
    rw [hpartition, walkCount_succ]
    apply sum_congr rfl
    intro z _
    rw [hfiber z, ih z]

theorem walkSequences_card_le_simplePaths (Adj : V → V → Prop) (x y : V) (k : ℕ) :
    (walkSequences Adj x y (k + 1)).card ≤ (simplePaths Adj x y (k + 1)).card +
      (k + 1) * (k + 3) * Fintype.card V ^ k := by
  classical
  have h := simple_internal_count x y (walkSequences Adj x y (k + 1))
  convert h using 3
  ext f
  simp [InternalSimple]

omit [Fintype V] in
private theorem mem_pathBundles_has_internal {x y : V} {f : Fin n → V} {e : Sym2 V}
    (hn : 1 ≤ n) (he : e ∈ pathBundles x y f) : ∃ i : Fin n, f i ∈ e := by
  rcases mem_image.mp he with ⟨j, _, rfl⟩
  by_cases h : j.val = 0
  · have h₁ : 0 < j.succ.val := by simp
    have h₂ : j.succ.val < n + 1 := by simp only [Fin.val_succ]; omega
    obtain ⟨i, hi⟩ := internal_position_exists j.succ h₁ h₂
    refine ⟨i, ?_⟩
    rw [← pathVertex_internal x y f i, hi]
    simp [pathEdge]
  · have h₁ : 0 < j.castSucc.val := by simpa using Nat.pos_of_ne_zero h
    have h₂ : j.castSucc.val < n + 1 := j.isLt
    obtain ⟨i, hi⟩ := internal_position_exists j.castSucc h₁ h₂
    refine ⟨i, ?_⟩
    rw [← pathVertex_internal x y f i, hi]
    simp [pathEdge]

omit [Fintype V] in
theorem mem_pathBundles_internal_vertex {x y z : V} {f : Fin n → V} {e : Sym2 V}
    (he : e ∈ pathBundles x y f) (hz : z ∈ e) (hx : z ≠ x) (hy : z ≠ y) :
    ∃ i : Fin n, f i = z := by
  rcases mem_image.mp he with ⟨j, _, rfl⟩
  have hp {a : Fin (n + 2)} (ha : z = pathVertex x y f a) : ∃ i : Fin n, f i = z := by
    have h₁ : a.val ≠ 0 := by
      intro ha0
      have ha' : a = 0 := Fin.ext ha0
      exact hx (ha.trans (by simp [ha']))
    have h₂ : a.val ≠ n + 1 := by
      intro hal
      have ha' : a = Fin.last (n + 1) := Fin.ext hal
      exact hy (ha.trans (by simp [ha']))
    obtain ⟨i, rfl⟩ := internal_position_exists a (by omega) (by omega)
    rw [pathVertex_internal] at ha
    exact ⟨i, ha.symm⟩
  have h : z = pathVertex x y f j.castSucc ∨ z = pathVertex x y f j.succ := by
    simpa [pathEdge] using hz
  exact h.elim hp hp

/-- The coordinate influence is the number of fixed-endpoint paths using
the unordered pair. A used pair contains an internal vertex, which every
one of these paths must visit. -/
theorem card_paths_through_bundle (x y : V) (k : ℕ) (W : Finset (Fin (k + 1) → V))
    (simple : ∀ f ∈ W, InternalSimple x y f) (e : Sym2 V) :
    (W.filter (fun f => e ∈ pathBundles x y f)).card ≤
      (k + 1) * Fintype.card V ^ k := by
  let A := W.filter (fun f => e ∈ pathBundles x y f)
  by_cases he : A.Nonempty
  · obtain ⟨f, hf⟩ := he
    obtain ⟨hfW, hf⟩ := mem_filter.mp hf
    obtain ⟨i, hi⟩ := mem_pathBundles_has_internal (by omega) hf
    let z := f i
    have hx := (simple f hfW).2 i
    let U := fun i : Fin (k + 1) => univ.filter (fun g : Fin (k + 1) → V => g i = z)
    have hsub : A ⊆ univ.biUnion U := by
      intro g hg
      obtain ⟨i, hi⟩ := mem_pathBundles_internal_vertex (mem_filter.mp hg).2 hi hx.1 hx.2
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    calc
      A.card ≤ (univ.biUnion U).card := card_le_card hsub
      _ ≤ ∑ i, (U i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin (k + 1), Fintype.card V ^ k := sum_le_sum (fun i _ => card_fixed_coordinate i z)
      _ = _ := by simp
  · change A.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp he]
    exact Nat.zero_le _

/-- The squared coordinate influences have the exact power required in the
bounded-difference argument. First bound the largest pair influence, and
then count all path-pair incidences by summing the path lengths. -/
theorem sum_sq_bundle_influence (x y : V) (k : ℕ) (W : Finset (Fin (k + 1) → V))
    (simple : ∀ f ∈ W, InternalSimple x y f) :
    ∑ e : Sym2 V, (W.filter (fun f => e ∈ pathBundles x y f)).card ^ 2 ≤
      (k + 1) * (k + 2) * Fintype.card V ^ (2 * k + 1) := by
  let load (e : Sym2 V) := (W.filter (fun f => e ∈ pathBundles x y f)).card
  let cap := (k + 1) * Fintype.card V ^ k
  have hcap : ∀ e, load e ≤ cap := card_paths_through_bundle x y k W simple
  have total : ∑ e, load e ≤ W.card * (k + 2) := by
    calc
      ∑ e, load e = ∑ e : Sym2 V, ∑ f ∈ W, if e ∈ pathBundles x y f then 1 else 0 := by
        simp only [load, card_filter]
      _ = ∑ f ∈ W, ∑ e : Sym2 V, if e ∈ pathBundles x y f then 1 else 0 := sum_comm
      _ = ∑ f ∈ W, (pathBundles x y f).card := by
        apply sum_congr rfl
        intro f _
        rw [← sum_filter]
        simp
      _ ≤ ∑ _f ∈ W, (k + 2) := sum_le_sum (fun f _ => card_pathBundles_le x y f)
      _ = _ := by simp
  have hW : W.card ≤ Fintype.card V ^ (k + 1) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using card_le_univ W
  calc
    ∑ e, load e ^ 2 ≤ ∑ e : Sym2 V, cap * load e := sum_le_sum (fun e _ => by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (hcap e))
    _ = cap * ∑ e, load e := (mul_sum _ _ _).symm
    _ ≤ cap * (Fintype.card V ^ (k + 1) * (k + 2)) :=
      Nat.mul_le_mul_left _ (total.trans (Nat.mul_le_mul_right _ hW))
    _ = _ := by
      dsimp only [cap]
      rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add]
      ring

/-- A single coefficient works for both the original odd paths and their
one-edge extensions when the side scale is at least half the order. -/
theorem sum_sq_bundle_influence_scale (x y : V) (k L m : ℕ)
    (length_le : k + 2 ≤ L + 1) (order_le : Fintype.card V ≤ 2 * m)
    (W : Finset (Fin (k + 1) → V)) (simple : ∀ f ∈ W, InternalSimple x y f) :
    ∑ e : Sym2 V, (W.filter (fun f => e ∈ pathBundles x y f)).card ^ 2 ≤
      (L * (L + 1) * 2 ^ (2 * L - 1)) * m ^ (2 * k + 1) := by
  have hN := sum_sq_bundle_influence x y k W simple
  have hs : (k + 1) * (k + 2) * 2 ^ (2 * k + 1) ≤ L * (L + 1) * 2 ^ (2 * L - 1) := by
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) length_le)
      (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ (k + 1) * (k + 2) * Fintype.card V ^ (2 * k + 1) := hN
    _ ≤ (k + 1) * (k + 2) * (2 * m) ^ (2 * k + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order_le _)
    _ = ((k + 1) * (k + 2) * 2 ^ (2 * k + 1)) * m ^ (2 * k + 1) := by
      simp only [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hs

#audit_mathlib_axioms pathEdge_injective
#audit_mathlib_axioms card_walkSequences
#audit_mathlib_axioms sum_sq_bundle_influence
#audit_mathlib_axioms sum_sq_bundle_influence_scale

end Stiebitz.PalettePathCounting
