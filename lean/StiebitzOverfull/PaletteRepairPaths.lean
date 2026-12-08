import StiebitzOverfull.PaletteRepairScheduling
import StiebitzOverfull.PalettePathFamilies

/-! Rejection counts for the ordered internal tuples of the manuscript's
switching paths. Edge positions use unordered pairs. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.PaletteRepair

open PalettePathCounting

variable {V : Type} [Fintype V]

/-- The set of unordered pairs incident to a vertex on the underlying vertex set. -/
noncomputable def pairIncidence (v : V) : Finset (Sym2 V) :=
  univ.image (fun w => s(v, w))

@[simp] theorem mem_pairIncidence {v : V} {e : Sym2 V} : e ∈ pairIncidence v ↔ v ∈ e := by
  simp only [pairIncidence, Finset.mem_image, Finset.mem_univ, true_and]
  simpa only [eq_comm] using (Sym2.mem_iff_exists (x := v) (z := e)).symm

/-- The moved-bundle incidence count bounds the number of allowed neighbors
at either fixed endpoint of an edge position. -/
theorem card_pairNeighbors_le (D : Finset (Sym2 V)) (v : V) :
    (univ.filter (fun w => s(w, v) ∈ D)).card ≤ (D ∩ pairIncidence v).card := by
  let neighbors := univ.filter (fun w => s(w, v) ∈ D)
  let f (w : V) : Sym2 V := s(w, v)
  have hinj : Function.Injective f := by
    intro a b h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.1
    · exact h.1.trans h.2
  have hsubset : neighbors.image f ⊆ D ∩ pairIncidence v := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2,
      mem_pairIncidence.mpr (Sym2.mem_mk_right w v)⟩
  simpa only [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsubset

omit [Fintype V] in
private theorem pathEdge_first {k : ℕ} (x y : V) (f : Fin (k+1) → V) :
    pathEdge x y f 0 = s(x, f 0) := by
  unfold pathEdge
  have h₁ : Fin.castSucc (0 : Fin (k+2)) = 0 := Fin.ext rfl
  have h₂ : Fin.succ (0 : Fin (k+2)) = (0 : Fin (k+1)).succ.castSucc := Fin.ext rfl
  rw [h₁,h₂,pathVertex_zero,pathVertex_internal]

omit [Fintype V] in
private theorem pathEdge_final {k : ℕ} (x y : V) (f : Fin (k+1) → V) :
    pathEdge x y f (Fin.last (k+1)) = s(f (Fin.last k), y) := by
  unfold pathEdge
  have h₁ : (Fin.last (k+1)).castSucc = (Fin.last k).succ.castSucc := Fin.ext rfl
  have h₂ : (Fin.last (k+1)).succ = Fin.last (k+2) := Fin.ext rfl
  rw [h₁,h₂,pathVertex_internal,pathVertex_last]

omit [Fintype V] in
private theorem pathEdge_middle {k : ℕ} (x y : V) (f : Fin (k+1) → V) (i : Fin k) :
    pathEdge x y f i.castSucc.succ = s(f i.castSucc, f i.succ) := by
  unfold pathEdge
  have h₂ : i.castSucc.succ.succ = i.succ.succ.castSucc := Fin.ext rfl
  rw [h₂,pathVertex_internal,pathVertex_internal]

private theorem card_using_pair_at_position {k : ℕ}
    (D : Finset (Sym2 V)) (Δ : ℕ) (hD : ∀ v, (D ∩ pairIncidence v).card ≤ Δ)
    (x y : V) (i : Fin (k+2)) :
    ((univ : Finset (Fin (k+1) → V)).filter (fun f => pathEdge x y f i ∈ D)).card ≤
      Δ * Fintype.card V ^ k := by
  classical
  let neighbors (v : V) : Finset V := univ.filter (fun w => s(w,v) ∈ D)
  have hn (v : V) : (neighbors v).card ≤ Δ := (card_pairNeighbors_le D v).trans (hD v)
  have hfixed (v : V) (j : Fin (k+1)) :
      ((univ : Finset (Fin (k+1) → V)).filter (fun f => s(f j,v) ∈ D)).card ≤
        Δ * Fintype.card V ^ k := by
    have heq (f : Fin (k+1) → V) : (s(f j,v) ∈ D) = (f j ∈ neighbors v) := by
      simp [neighbors]
    simpa only [heq] using
      (card_coordinate_in j (neighbors v)).trans (Nat.mul_le_mul_right _ (hn v))
  refine Fin.cases ?_ (fun j => ?_) i
  · have heq (f : Fin (k+1) → V) : pathEdge x y f 0 = s(f 0, x) :=
      (pathEdge_first x y f).trans Sym2.eq_swap
    simpa only [heq] using hfixed x 0
  · refine Fin.lastCases ?_ (fun d => ?_) j
    · have he : (Fin.last k).succ = Fin.last (k+1) := Fin.ext rfl
      simp_rw [he, pathEdge_final]
      exact hfixed y (Fin.last k)
    · simp_rw [pathEdge_middle]
      rw [mul_comm Δ]
      let Adj (u v : V) := s(u, v) ∈ D
      have hn' (w : V) : (@Finset.filter V (fun v => Adj v w)
          (fun v => Classical.propDecidable (Adj v w)) univ).card ≤ Δ := by
        have heq : @Finset.filter V (fun v => Adj v w)
            (fun v => Classical.propDecidable (Adj v w)) univ = neighbors w := by
          ext z
          simp [Adj, neighbors]
        rw [heq]
        exact hn w
      have h := card_related_coordinates (i := d.castSucc) (j := d.succ)
        (fun h => by have h' := congrArg Fin.val h; simp at h')
        Adj Δ hn'
      convert h using 2
      ext f
      simp [Adj]

/-- The count of paths surviving a set of high-load internal vertices and a
set of already-used pairs. A fixed internal position costs one coordinate.
For a pair position the maximum moved-pair degree replaces one coordinate. -/
theorem card_paths_after_avoidance {n : ℕ} (hn : 0 < n) (x y : V)
    (F : Finset (Fin n → V)) (high : Finset V) (D : Finset (Sym2 V)) (Δ : ℕ)
    (hD : ∀ v, (D ∩ pairIncidence v).card ≤ Δ) :
    F.card ≤ (F.filter (fun f => (∀ i, f i ∉ high) ∧ Disjoint (pathBundles x y f) D)).card +
      (n * high.card + (n+1) * Δ) * Fintype.card V ^ (n-1) := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let good (f : Fin (k+1) → V) := (∀ i, f i ∉ high) ∧ Disjoint (pathBundles x y f) D
  let Index := Fin (k+1) ⊕ Fin (k+2)
  let rejected : Index → Finset (Fin (k+1) → V)
    | .inl i => univ.filter (fun f => f i ∈ high)
    | .inr i => univ.filter (fun f => pathEdge x y f i ∈ D)
  have hcover : F.filter (fun f => ¬good f) ⊆ (univ : Finset Index).biUnion rejected := by
    intro f hf
    have hbad := (Finset.mem_filter.mp hf).2
    by_cases h : ∀ i, f i ∉ high
    · have hpair : ¬ Disjoint (pathBundles x y f) D := fun hp => hbad ⟨h,hp⟩
      rw [Finset.disjoint_left] at hpair
      push Not at hpair
      obtain ⟨p, hp, hpD⟩ := hpair
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_biUnion.mpr ⟨.inr i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpD⟩⟩
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact Finset.mem_biUnion.mpr ⟨.inl i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let cost : Index → ℕ
    | .inl _ => high.card * Fintype.card V ^ k
    | .inr _ => Δ * Fintype.card V ^ k
  have hcost (i : Index) : (rejected i).card ≤ cost i := by
    rcases i with i | i
    · exact card_coordinate_in i high
    · exact card_using_pair_at_position D Δ hD x y i
  have hbad :
      (F.filter (fun f => ¬ good f)).card ≤
        ((k+1) * high.card + (k+2) * Δ) * Fintype.card V ^ k := by
    calc
      _ ≤ ((univ : Finset Index).biUnion rejected).card := Finset.card_le_card hcover
      _ ≤ ∑ i : Index, (rejected i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Index, cost i := Finset.sum_le_sum (fun i _ => hcost i)
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp [cost, Finset.sum_const, add_mul, mul_assoc]
  have hall := Finset.card_filter_add_card_filter_not good (s := F)
  change F.card ≤ (F.filter good).card + _
  simpa only [Nat.succ_sub_one] using hall.ge.trans (Nat.add_le_add_left hbad _)

/-- A bounded number of removed paths leaves a witness that avoids the
already-used edges and the saturated internal vertices. -/
theorem exists_path_after_avoidance {n : ℕ} (hn : 0 < n) (x y : V)
    (F : Finset (Fin n → V)) (high : Finset V) (D : Finset (Sym2 V)) (Δ : ℕ)
    (hD : ∀ v, (D ∩ pairIncidence v).card ≤ Δ)
    (hsize : (n * high.card + (n+1) * Δ) * Fintype.card V ^ (n-1) < F.card) :
    ∃ f ∈ F, Disjoint (univ.image f) high ∧ Disjoint (pathBundles x y f) D := by
  let good (f : Fin n → V) := (∀ i, f i ∉ high) ∧ Disjoint (pathBundles x y f) D
  have hcount := card_paths_after_avoidance hn x y F high D Δ hD
  change F.card ≤ (F.filter good).card + _ at hcount
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (F.filter good).card by omega)
  obtain ⟨hf, hav, hD'⟩ := Finset.mem_filter.mp hf
  refine ⟨f, hf, Finset.disjoint_left.mpr ?_, hD'⟩
  intro v hv hhigh
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact hav i hhigh

noncomputable def endpointLoad (x y v : V) : ℕ :=
  (if v = x then 1 else 0) + (if v = y then 1 else 0)

/-- A switching path uses at most two pairs at each internal vertex and one
per endpoint occurrence. When both endpoints agree they contribute twice. -/
theorem card_incident_pathBundles {n : ℕ} {x y : V} {f : Fin n → V}
    (hf : InternalSimple x y f) (v : V) :
    (pathBundles x y f ∩ pairIncidence v).card ≤
      (if v ∈ (univ.image f : Finset V) then 2 else 0) + endpointLoad x y v := by
  classical
  let positions := (univ : Finset (Fin (n+1))).filter (fun i => v ∈ pathEdge x y f i)
  have hsub : pathBundles x y f ∩ pairIncidence v ⊆ positions.image (pathEdge x y f) := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he).1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_pairIncidence.mp (Finset.mem_inter.mp he).2⟩, rfl⟩
  apply ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
  by_cases hinternal : v ∈ (univ.image f : Finset V)
  · rw [if_pos hinternal]
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hinternal
    have hpos : positions ⊆ ({d.castSucc, d.succ} : Finset (Fin (n+1))) := by
      intro i hi
      have hv := (Finset.mem_filter.mp hi).2
      rcases Sym2.mem_iff.mp hv with hl | hr
      · have he : d.succ.castSucc = i.castSucc :=
          pathVertex_eq_internal_position hf (by simpa only [pathVertex_internal] using hl)
        have hi' : i = d.succ := Fin.ext ((congrArg Fin.val he).symm)
        simp [hi']
      · have he : d.succ.castSucc = i.succ :=
          pathVertex_eq_internal_position hf (by simpa only [pathVertex_internal] using hr)
        have hval := congrArg Fin.val he
        have hi' : i = d.castSucc := by apply Fin.ext; simp at hval ⊢; omega
        simp [hi']
    have hc : positions.card ≤ 2 := (Finset.card_le_card hpos).trans Finset.card_le_two
    omega
  · rw [if_neg hinternal, zero_add]
    let first : Finset (Fin (n+1)) := if v = x then {0} else ∅
    let last : Finset (Fin (n+1)) := if v = y then {Fin.last n} else ∅
    have hpos : positions ⊆ first ∪ last := by
      have avoid (i : Fin n) : v ≠ f i := fun he =>
        hinternal (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩)
      intro i hi
      have hv := (Finset.mem_filter.mp hi).2
      rcases Sym2.mem_iff.mp hv with hl | hr
      · have hi0 : i = 0 := by
          by_contra hne
          have hv0 : 0 < i.castSucc.val := by
            have hnot : i.val ≠ 0 := fun he => hne (Fin.ext he)
            exact Nat.pos_of_ne_zero hnot
          obtain ⟨d, hd⟩ := internal_position_exists i.castSucc hv0 i.isLt
          rw [← hd, pathVertex_internal] at hl
          exact avoid d hl
        subst i
        have hvx : v = x := by simpa only [Fin.castSucc_zero, pathVertex_zero] using hl
        simp [first, hvx]
      · have hien : i = Fin.last n := by
          by_contra hne
          have hnot : i.val ≠ n := fun he => hne (Fin.ext he)
          have hiLt := i.isLt
          have hh : i.succ.val < n + 1 := by simp; omega
          obtain ⟨d, hd⟩ := internal_position_exists i.succ (Nat.zero_lt_succ _) hh
          rw [← hd, pathVertex_internal] at hr
          exact avoid d hr
        subst i
        have hvy : v = y := by simpa only [Fin.succ_last, pathVertex_last] using hr
        simp [last, hvy]
    have hcount : first.card + last.card = endpointLoad x y v := by
      simp only [endpointLoad, first, last, apply_ite Finset.card, Finset.card_singleton, Finset.card_empty]
    rw [← hcount]
    exact (Finset.card_le_card hpos).trans (Finset.card_union_le first last)

/-- The concrete scheduler for the internal-path families of both palette
arguments. Distinct requests have disjoint unordered edge sets. -/
theorem schedule_simple_palette_repairs {J : Type} [Fintype J]
    (L T B : ℕ) (n : J → ℕ) (x y : J → V) (F : ∀ j, Finset (Fin (n j) → V))
    (hlen : ∀ j, 2 ≤ n j ∧ n j ≤ L)
    (hsimple : ∀ j f, f ∈ F j → InternalSimple (x j) (y j) f)
    (hend : ∀ v, (∑ j, endpointLoad (x j) (y j) v) ≤ B)
    (hsize : ∀ (j : J) (h : ℕ), T * h ≤ L * Fintype.card J →
      (n j * h + (n j+1) * (2*T+B)) * Fintype.card V ^ (n j-1) < (F j).card) :
    ∃ paths : ∀ j, Fin (n j) → V,
      (∀ j, paths j ∈ F j) ∧
      (∀ j, Function.Injective (pathEdge (x j) (y j) (paths j))) ∧
      (∀ i j, i ≠ j → Disjoint (pathBundles (x i) (y i) (paths i)) (pathBundles (x j) (y j) (paths j))) ∧
      (∀ v, (usedBundles (fun j f => pathBundles (x j) (y j) f) univ paths ∩ pairIncidence v).card ≤ 2*T+B) := by
  have hinside (j : J) (f : Fin (n j) → V) (_hf : f ∈ F j) :
      (univ.image f : Finset V).card ≤ L := by
    have hc : (univ.image f : Finset V).card ≤ n j := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (s := (univ : Finset (Fin (n j)))) (f := f))
    exact hc.trans (hlen j).2
  have hincEq (S T : Finset (Sym2 V)) :
      @Inter.inter _ (@Finset.instInter _ (Classical.decEq _)) S T = S ∩ T := by
    ext e
    simp only [Finset.mem_inter]
  obtain ⟨paths,hfit,hdisj,_,hdeg⟩ := schedule_palette_repairs
    (fun _ f => univ.image f) (fun j f => pathBundles (x j) (y j) f)
    pairIncidence (fun j => endpointLoad (x j) (y j)) F L T B hinside
    (fun j f hf v => by rw [hincEq]; exact card_incident_pathBundles (hsimple j f hf) v)
    hend (fun j high D hh hd => exists_path_after_avoidance
      (by have := (hlen j).1; omega) (x j) (y j) (F j) high D (2*T+B)
      (fun v => by simpa only [hincEq] using hd v) (hsize j high.card hh))
  exact ⟨paths, hfit, fun j => pathEdge_injective (hlen j).1 (hsimple j _ (hfit j)), hdisj,
    fun v => by simpa only [hincEq] using hdeg v⟩

#audit_mathlib_axioms card_paths_after_avoidance
#audit_mathlib_axioms exists_path_after_avoidance
#audit_mathlib_axioms card_incident_pathBundles
#audit_mathlib_axioms schedule_simple_palette_repairs

end Stiebitz.PaletteRepair
