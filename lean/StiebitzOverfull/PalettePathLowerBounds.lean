import StiebitzOverfull.PalettePathFamilies

/-! Dense support walks supply the simple odd/even families used for
random layering and for repairs. All counts are on finite edge paths. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.PalettePathCounting

variable {V : Type} {n : ℕ}

private theorem pathVertex_cons_zero_step (x z y : V) (f : Fin n → V) :
    pathVertex x y (Fin.cons z f) (0 : Fin (n + 2)).succ = z := by
  change pathVertex x y (Fin.cons z f) (0 : Fin (n + 1)).succ.castSucc = z
  rw [pathVertex_internal, Fin.cons_zero]

private theorem pathVertex_cons_succ (x z y : V) (f : Fin n → V) (j : Fin (n + 2)) :
    pathVertex x y (Fin.cons z f) j.succ = pathVertex z y f j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl]
    simp
  · rw [show i.castSucc.succ = i.succ.castSucc from rfl]
    simp only [pathVertex, Fin.snoc_castSucc, Fin.cons_succ]

theorem isSupportWalk_cons (Adj : V → V → Prop) (x z y : V) (f : Fin n → V) :
    IsSupportWalk Adj x y (Fin.cons z f) ↔ Adj x z ∧ IsSupportWalk Adj z y f := by
  unfold IsSupportWalk
  rw [Fin.forall_fin_succ]
  apply and_congr
  · change Adj (pathVertex x y (Fin.cons z f) 0)
      (pathVertex x y (Fin.cons z f) (0 : Fin (n + 2)).succ) ↔ Adj x z
    rw [pathVertex_zero, pathVertex_cons_zero_step]
  · apply forall_congr'
    intro i
    rw [show i.succ.castSucc = i.castSucc.succ from rfl, pathVertex_cons_succ, pathVertex_cons_succ]

theorem isSupportWalk_first (Adj : V → V → Prop) (x y : V) (f : Fin (n + 1) → V)
    (walk : IsSupportWalk Adj x y f) : Adj x (f 0) := by
  rw [← Fin.cons_self_tail (q := f)] at walk
  exact ((isSupportWalk_cons Adj x (f 0) y (Fin.tail f)).mp walk).1

private theorem pathVertex_reverse (x y : V) (f : Fin n → V) (j : Fin (n + 2)) :
    pathVertex y x (f ∘ Fin.rev) j = pathVertex x y f j.rev := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · refine Fin.cases ?_ (fun a => ?_) i
    · change pathVertex y x (f ∘ Fin.rev) 0 = pathVertex x y f (Fin.rev 0)
      simp
    · rw [pathVertex_internal, Fin.rev_castSucc, Fin.rev_succ]
      rw [show a.rev.castSucc.succ = a.rev.succ.castSucc from rfl, pathVertex_internal]
      rfl

private theorem isSupportWalk_reverse (Adj : V → V → Prop) (symm : ∀ ⦃u v⦄, Adj u v → Adj v u)
    (x y : V) (f : Fin n → V) (walk : IsSupportWalk Adj x y f) :
    IsSupportWalk Adj y x (f ∘ Fin.rev) := by
  intro i
  rw [pathVertex_reverse, pathVertex_reverse, Fin.rev_castSucc, Fin.rev_succ]
  exact symm (walk i.rev)

variable [Fintype V]

theorem simplePaths_card_symm (Adj : V → V → Prop) (symm : ∀ ⦃u v⦄, Adj u v → Adj v u) (x y : V) :
    (simplePaths Adj x y n).card = (simplePaths Adj y x n).card := by
  classical
  let rev : (Fin n → V) ↪ (Fin n → V) :=
    ⟨fun f => f ∘ Fin.rev, fun f g h => funext fun i => by
      simpa using congrFun h i.rev⟩
  have simple_reverse {a b : V} (f : Fin n → V) (h : InternalSimple a b f) :
      InternalSimple b a (f ∘ Fin.rev) :=
    ⟨h.1.comp Fin.rev_injective, fun i => ⟨(h.2 i.rev).2, (h.2 i.rev).1⟩⟩
  have map_eq : (simplePaths Adj x y n).map rev = simplePaths Adj y x n := by
    ext f
    rw [mem_map, mem_simplePaths]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨walk, simple⟩ := mem_simplePaths.mp hg
      exact ⟨isSupportWalk_reverse Adj symm x y g walk, simple_reverse g simple⟩
    · rintro ⟨walk, simple⟩
      refine ⟨rev f, mem_simplePaths.mpr
        ⟨isSupportWalk_reverse Adj symm y x f walk, simple_reverse f simple⟩, ?_⟩
      funext i
      change f i.rev.rev = f i
      rw [Fin.rev_rev]
  rw [← map_eq, card_map]

theorem card_paths_avoid_vertex (A : Finset (Fin (n + 1) → V)) (x : V) :
    A.card ≤ (A.filter (fun f => ∀ i, f i ≠ x)).card + (n + 1) * Fintype.card V ^ n := by
  let bad := fun i : Fin (n + 1) => univ.filter (fun f : Fin (n + 1) → V => f i = x)
  have hsub : (A.filter fun f => ¬ ∀ i, f i ≠ x) ⊆ univ.biUnion bad := by
    intro f hf
    have notavoid := (mem_filter.mp hf).2
    push Not at notavoid
    obtain ⟨i, hi⟩ := notavoid
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hcap : (univ.biUnion bad).card ≤ (n + 1) * Fintype.card V ^ n := by
    calc
      _ ≤ ∑ i, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin (n + 1), Fintype.card V ^ n := sum_le_sum fun i _ => card_fixed_coordinate i x
      _ = _ := by simp
  have hsum := card_filter_add_card_filter_not (s := A) (fun f => ∀ i, f i ≠ x)
  exact hsum.symm.trans_le (Nat.add_le_add_left ((card_le_card hsub).trans hcap) _)

/-- Fixing the first internal vertex has the same coordinate cost as fixing
any other internal vertex. -/
theorem walkSequences_card_le_neighbor_count (Adj : V → V → Prop) [DecidableRel Adj] (x y : V) :
    (walkSequences Adj x y (n + 1)).card ≤ (univ.filter (Adj x)).card * Fintype.card V ^ n := by
  refine (card_le_card (t := univ.filter
    (fun f : Fin (n + 1) → V => f 0 ∈ univ.filter (Adj x))) ?_).trans
    (card_coordinate_in (0 : Fin (n + 1)) (univ.filter (Adj x)))
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
    isSupportWalk_first Adj x y f (mem_walkSequences.mp hf)⟩⟩

/-- Prepending one neighbour to a path that avoids the initial vertex.
Different first steps yield disjoint families of longer simple paths. -/
theorem prepend_simplePaths_count (Adj : V → V → Prop) (x y : V) (S : Finset V)
    (hadj : ∀ z ∈ S, Adj x z) (hne : ∀ z ∈ S, z ≠ x ∧ z ≠ y) :
    ∑ z ∈ S, ((simplePaths Adj z y n).filter (fun f => ∀ i, f i ≠ x)).card ≤
      (simplePaths Adj x y (n + 1)).card := by
  let shorter (z : V) := (simplePaths Adj z y n).filter (fun f => ∀ i, f i ≠ x)
  let lift (z : V) : (Fin n → V) ↪ (Fin (n + 1) → V) :=
    ⟨fun f => Fin.cons z f, fun a b h => by
      funext i
      simpa using congrFun h i.succ⟩
  let longer (z : V) := (shorter z).map (lift z)
  have disj : (↑S : Set V).PairwiseDisjoint longer := by
    intro z _ w _ ne
    apply Finset.disjoint_left.mpr
    intro f hf hg
    obtain ⟨a, _, ha⟩ := mem_map.mp hf
    obtain ⟨b, _, hb⟩ := mem_map.mp hg
    have eq : Fin.cons (α := fun _ : Fin (n + 1) => V) z a =
        Fin.cons (α := fun _ : Fin (n + 1) => V) w b := ha.trans hb.symm
    apply ne
    simpa only [Fin.cons_zero] using congrFun eq 0
  have hsub : S.biUnion longer ⊆ simplePaths Adj x y (n + 1) := by
    intro g hg
    obtain ⟨z, hz, hg⟩ := mem_biUnion.mp hg
    obtain ⟨f, hf, rfl⟩ := mem_map.mp hg
    obtain ⟨hf, avoid⟩ := mem_filter.mp hf
    obtain ⟨walk, simple⟩ := mem_simplePaths.mp hf
    apply mem_simplePaths.mpr
    refine ⟨(isSupportWalk_cons Adj x z y f).mpr ⟨hadj z hz, walk⟩, ?_⟩
    refine ⟨Fin.cons_injective_of_injective (fun h => ?_) simple.1, ?_⟩
    · obtain ⟨i, hi⟩ := h
      exact (simple.2 i).1 hi
    · intro j
      refine Fin.cases (hne z hz) (fun i => ?_) j
      change Fin.cons (α := fun _ : Fin (n + 1) => V) z f i.succ ≠ x ∧
        Fin.cons (α := fun _ : Fin (n + 1) => V) z f i.succ ≠ y
      rw [Fin.cons_succ]
      exact ⟨avoid i, (simple.2 i).2⟩
  calc
    _ = ∑ z ∈ S, (longer z).card := by simp only [longer, card_map, shorter]
    _ = (S.biUnion longer).card := (card_biUnion disj).symm
    _ ≤ _ := card_le_card hsub

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Endpoints admitted by the odd walk hypothesis, in either orientation. -/
def oddPathEndpoints (K : PaletteGeometry V) (x y : V) : Prop :=
  K.admissible x y ∨ K.admissible y x

omit [Fintype V] [DecidableEq V] in
/-- Even repair paths have distinct endpoints and stay on the same side
in the bipartite case. -/
def evenPathEndpoints (K : PaletteGeometry V) (x y : V) : Prop :=
  x ≠ y ∧ match K with
  | .ordinary => True
  | .bipartite A => x ∈ A ↔ y ∈ A

omit [Fintype V] [DecidableEq V] in
theorem oddPathEndpoints_of_even_of_adj {Adj : V → V → Prop} {K : PaletteGeometry V}
    (fit : K.respects Adj) {x y z : V} (same : evenPathEndpoints K x y) (step : Adj x z) :
    oddPathEndpoints K z y := by
  cases K with
  | ordinary => exact Or.inl trivial
  | bipartite A =>
    have hsame : x ∈ A ↔ y ∈ A := same.2
    have hcross := fit x z step
    by_cases h : x ∈ A
    · exact Or.inr ⟨hsame.mp h, hcross.mp h⟩
    · exact Or.inl ⟨by by_contra! hn; exact h (hcross.mpr hn), fun hy => h (hsame.mpr hy)⟩

set_option maxHeartbeats 1200000 in
/-- A fixed positive support-walk constant gives uniform positive
constants for the odd-length and even-length candidate families.
An endpoint witness is only needed in order to derive the initial
neighbour count. In a bipartite block it follows from nonempty sides. -/
theorem dense_support_candidate_paths (b : ℝ) (hb : 0 < b) (k : ℕ) :
    ∃ (γ : ℝ) (M : ℕ), 0 < γ ∧ 1 ≤ M ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (Adj : V → V → Prop) [DecidableRel Adj]
        (K : PaletteGeometry V),
        (∀ ⦃u v⦄, Adj u v → Adj v u) → (∀ x, ¬ Adj x x) →
        Fintype.card V ≤ 2 * K.scale → K.respects Adj →
        (∀ x, ∃ y, oddPathEndpoints K x y) → M ≤ K.scale → K.hasWalks Adj b (k + 2) →
        (∀ x y, oddPathEndpoints K x y →
          γ * (K.scale : ℝ) ^ (k + 1) ≤ ((simplePaths Adj x y (k + 1)).card : ℝ)) ∧
        (∀ x y, evenPathEndpoints K x y →
          γ * (K.scale : ℝ) ^ (k + 2) ≤ ((simplePaths Adj x y (k + 2)).card : ℝ)) := by
  let t : ℝ := 2 ^ k
  let loss : ℝ := (k + 1) * (k + 3) * t
  let avoidLoss : ℝ := (k + 1) * t
  let α := b / 2
  let β := b / 4
  let d := α / t
  have ht : 0 < t := by dsimp [t]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hd : 0 < d := div_pos hα ht
  let γ := min β (d / 2 * β)
  let floor : ℝ := max 1 (max (loss / α) (max (avoidLoss / β) (2 / d)))
  obtain ⟨M, hM⟩ := exists_nat_gt floor
  have hM1 : (1 : ℝ) ≤ M := (le_max_left (1 : ℝ) _).trans hM.le
  refine ⟨γ, M, lt_min hβ (mul_pos (by positivity) hβ), by exact_mod_cast hM1, ?_⟩
  intro U _ _ Adj _ K symm loopless size fit witness large walks
  let m : ℝ := K.scale
  have hlarge : (M : ℝ) ≤ m := by
    change (M : ℝ) ≤ (K.scale : ℝ)
    exact_mod_cast large
  have hfloor : floor ≤ m := hM.le.trans hlarge
  have hm : 0 < m := zero_lt_one.trans_le (hM1.trans hlarge)
  have h1 : loss ≤ α * m := by
    have h : loss / α ≤ m := (le_max_left (loss / α) _).trans ((le_max_right _ _).trans hfloor)
    linarith only [(div_le_iff₀ hα).mp h]
  have h2 : avoidLoss ≤ β * m := by
    have h : avoidLoss / β ≤ m :=
      (le_max_left (avoidLoss / β) _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hfloor))
    linarith only [(div_le_iff₀ hβ).mp h]
  have h3 : 2 ≤ d * m := by
    have h : 2 / d ≤ m :=
      (le_max_right _ (2 / d)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hfloor))
    linarith only [(div_le_iff₀ hd).mp h]
  have hN : (Fintype.card U : ℝ) ≤ 2 * m := by
    change (Fintype.card U : ℝ) ≤ 2 * (K.scale : ℝ)
    exact_mod_cast size
  have hpow : (Fintype.card U : ℝ) ^ k ≤ t * m ^ k := by
    calc
      _ ≤ (2 * m) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
      _ = _ := mul_pow _ _ _
  have odddirect (x y : U) (hxy : K.admissible x y) :
      α * m ^ (k + 1) ≤ ((simplePaths Adj x y (k + 1)).card : ℝ) := by
    have lower : b * m ^ (k + 1) ≤ ((walkSequences Adj x y (k + 1)).card : ℝ) := by
      rw [card_walkSequences]
      have hw := walks x y hxy
      change b * m ^ (k + 2 - 1) ≤ (walkCount Adj x (k + 2) y : ℝ) at hw
      rwa [show k + 2 - 1 = k + 1 by omega] at hw
    have lost : ((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * (Fintype.card U : ℝ) ^ k ≤
        α * m ^ (k + 1) := by
      have hh := mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) :
          0 ≤ ((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))
      push_cast at hh ⊢
      calc
        _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 3) * (t * m ^ k) := hh
        _ = loss * m ^ k := by dsimp only [loss]; ring
        _ ≤ (α * m) * m ^ k := mul_le_mul_of_nonneg_right h1 (pow_nonneg hm.le _)
        _ = _ := by rw [pow_succ]; ring
    have card := walkSequences_card_le_simplePaths Adj x y k
    have total : ((walkSequences Adj x y (k + 1)).card : ℝ) ≤
        ((simplePaths Adj x y (k + 1)).card : ℝ) +
        ((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * (Fintype.card U : ℝ) ^ k := by
      exact_mod_cast card
    dsimp only [α] at lost ⊢
    linarith only [lower, total, lost]
  have oddpath (x y : U) (hxy : oddPathEndpoints K x y) :
      α * m ^ (k + 1) ≤ ((simplePaths Adj x y (k + 1)).card : ℝ) := by
    rcases hxy with h | h
    · exact odddirect x y h
    · rw [simplePaths_card_symm Adj symm x y]
      exact odddirect y x h
  have hdegree (x : U) :
      d * m ≤ ((univ.filter (Adj x)).card : ℝ) := by
    obtain ⟨y, hy⟩ := witness x
    have hsub : simplePaths Adj x y (k + 1) ⊆ walkSequences Adj x y (k + 1) := filter_subset _ _
    have hw := (oddpath x y hy).trans (show ((simplePaths Adj x y (k + 1)).card : ℝ) ≤
        ((walkSequences Adj x y (k + 1)).card : ℝ) by exact_mod_cast card_le_card hsub)
    have hu : ((walkSequences Adj x y (k + 1)).card : ℝ) ≤
        ((univ.filter (Adj x)).card : ℝ) * (Fintype.card U : ℝ) ^ k := by
      exact_mod_cast walkSequences_card_le_neighbor_count Adj x y (n := k)
    have hv := hw.trans (hu.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)))
    have hv' : (α * m) * m ^ k ≤ (((univ.filter (Adj x)).card : ℝ) * t) * m ^ k := by
      have hL : (α * m) * m ^ k = α * m ^ (k + 1) := by rw [pow_succ]; ring
      rwa [hL, mul_assoc]
    have hw' := le_of_mul_le_mul_right hv' (pow_pos hm _)
    have hfinal := (div_le_iff₀ ht).mpr hw'
    simpa [d, div_mul_eq_mul_div] using hfinal
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · have hle : γ ≤ α := (min_le_left _ _).trans (by dsimp [β, α]; linarith)
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hm.le _)).trans (oddpath x y hxy)
  let S := (univ.filter (Adj x)).erase y
  have Slarge : d / 2 * m ≤ (S.card : ℝ) := by
    have hd0 := hdegree x
    have hdel : ((univ.filter (Adj x)).card : ℝ) ≤ (S.card : ℝ) + 1 := by
      by_cases hy : y ∈ (univ.filter (Adj x))
      · exact_mod_cast (card_erase_add_one hy).ge
      · rw [show S = univ.filter (Adj x) from erase_eq_of_notMem hy]
        linarith
    linarith only [hd0, hdel, h3]
  have hadj (z : U) (hz : z ∈ S) : Adj x z := (mem_filter.mp (mem_erase.mp hz).2).2
  have hne (z : U) (hz : z ∈ S) : z ≠ x ∧ z ≠ y := by
    refine ⟨fun eq => loopless x (eq ▸ hadj z hz), (mem_erase.mp hz).1⟩
  let A (z : U) := (simplePaths Adj z y (k + 1)).filter (fun f => ∀ i, f i ≠ x)
  have Alarge (z : U) (hz : z ∈ S) : β * m ^ (k + 1) ≤ (A z).card := by
    have hodd := oddpath z y (oddPathEndpoints_of_even_of_adj fit hxy (hadj z hz))
    have htotal : ((simplePaths Adj z y (k + 1)).card : ℝ) ≤
        ((A z).card : ℝ) + ((k + 1 : ℕ) : ℝ) * (Fintype.card U : ℝ) ^ k := by
      exact_mod_cast card_paths_avoid_vertex (simplePaths Adj z y (k + 1)) x
    have lost : ((k + 1 : ℕ) : ℝ) * (Fintype.card U : ℝ) ^ k ≤ β * m ^ (k + 1) := by
      calc
        _ ≤ ((k + 1 : ℕ) : ℝ) * (t * m ^ k) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = avoidLoss * m ^ k := by push_cast; dsimp only [avoidLoss]; ring
        _ ≤ (β * m) * m ^ k := mul_le_mul_of_nonneg_right h2 (pow_nonneg hm.le _)
        _ = _ := by rw [pow_succ]; ring
    dsimp only [α] at hodd
    dsimp only [β] at lost ⊢
    linarith only [hodd, htotal, lost]
  have hcount : ∑ z ∈ S, ((A z).card : ℝ) ≤ ((simplePaths Adj x y (k + 2)).card : ℝ) := by
    exact_mod_cast prepend_simplePaths_count Adj x y S hadj hne (n := k + 1)
  calc
    _ ≤ (d / 2 * β) * m ^ (k + 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hm.le _)
    _ = (d / 2 * m) * (β * m ^ (k + 1)) := by rw [pow_succ]; ring
    _ ≤ (S.card : ℝ) * (β * m ^ (k + 1)) :=
      mul_le_mul_of_nonneg_right Slarge (mul_nonneg hβ.le (pow_nonneg hm.le _))
    _ = ∑ _z ∈ S, β * m ^ (k + 1) := by simp
    _ ≤ _ := (sum_le_sum Alarge).trans hcount

#audit_mathlib_axioms simplePaths_card_symm
#audit_mathlib_axioms prepend_simplePaths_count
#audit_mathlib_axioms dense_support_candidate_paths

end Stiebitz.PalettePathCounting
