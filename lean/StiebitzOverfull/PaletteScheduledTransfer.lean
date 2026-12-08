import StiebitzOverfull.PaletteMatchedRequests

/-! The complete repair on unordered bundles, including the surviving
path families after the disjoint transfers have been applied. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteRepair

open PalettePathCounting

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
private def extendVertices {n : ℕ} (u v : V) (f : Fin n → V) (j : ℕ) : V :=
  if h : j < n + 2 then pathVertex u v f ⟨j, h⟩ else v

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
private theorem extend_pathEdge {n : ℕ} {u v : V} {f : Fin n → V} {j : ℕ} (h : j < n + 1) :
    s(extendVertices u v f j, extendVertices u v f (j + 1)) = pathEdge u v f ⟨j, h⟩ := by
  simp only [extendVertices, dif_pos (show j < n + 2 by omega),
    dif_pos (show j + 1 < n + 2 by omega), pathEdge]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
private theorem scheduled_mem_used {I : Type} {C : J → Type} (bundles : ∀ j, C j → Finset I)
    (S : Finset J) (f : ∀ j, C j) {r : J} (hr : r ∈ S) {e : I}
    (he : e ∈ bundles r (f r)) : e ∈ usedBundles bundles S f := by
  classical
  unfold usedBundles
  exact Finset.mem_biUnion.mpr ⟨r, hr, he⟩

omit [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
private theorem scheduled_mem_pathBundles {n : ℕ} (u v : V) (f : Fin n → V) {e : Sym2 V}
    (k : Fin (n+1)) (he : pathEdge u v f k = e) : e ∈ pathBundles u v f := by
  classical
  unfold pathBundles
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, he⟩

set_option maxHeartbeats 4500000 in
/-- Execute all degree repairs on disjoint physical bundles. The same set
of used bundles identifies unchanged counts and surviving paths. -/
theorem exists_scheduled_palette_transfer (L layers : ℕ)
    (hL : 3 ≤ L) (oddL : Odd L)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    (K : PaletteGeometry V), Fintype.card J ≤ layers → ∀ (h : ℕ), M ≤ K.scale →
    (h : ℝ) ≤ ε * (K.scale : ℝ) ^ (2/3 : ℝ) →
    ∀ (incident : V → Finset (Sym2 V)) (Adj : V → V → Prop)
    (_noLoop : ∀ v, ¬ Adj v v)
    (_edges : ∀ u v, Adj u v → ∀ w, s(u,v) ∈ incident w ↔ u = w ∨ v = w)
    (buffer : J) (initial lower upper : J → Sym2 V → ℤ) (wanted : J → V → ℤ),
    let deficit := fun j v => wanted j v - bundleDegree incident (initial j) v
    (∀ j e, lower j e ≤ initial j e ∧ initial j e ≤ upper j e) →
    (∀ v, (∑ j, wanted j v) = ∑ j, bundleDegree incident (initial j) v) →
    (∀ j, j ≠ buffer → BalancedDeficit K (deficit j)) →
    (∀ j v, (deficit j v).natAbs ≤ h) →
    (∀ i, i ≠ buffer → ∀ (op : Bool) (u v : V) (s : ℤ), |s| = 1 →
      (if op then oddPathEndpoints K u v else evenPathEndpoints K u v) →
      let n := if op then L - 1 else L
      ∃ F : Finset (Fin n → V), γ * (K.scale : ℝ) ^ n ≤ F.card ∧
        ∀ f ∈ F, InternalSimple u v f ∧ IsSupportWalk Adj u v f ∧ ∀ k : Fin (n + 1), ∀ layer,
          let e := pathEdge u v f k
          let value := initial layer e + transferFactor i buffer layer * alternatingSign s k.val
          lower layer e ≤ value ∧ value ≤ upper layer e) →
    ∃ (final : J → Sym2 V → ℤ) (used : Finset (Sym2 V)),
      (∀ j e, lower j e ≤ final j e ∧ final j e ≤ upper j e ∧ |final j e - initial j e| ≤ 1) ∧
      (∀ e, (∑ j, final j e) = ∑ j, initial j e) ∧
      (∀ j v, bundleDegree incident (final j) v = wanted j v) ∧
      (∀ j e, e ∉ used → final j e = initial j e) ∧
      (∀ v, (used ∩ pairIncidence v).card ≤ 2 * repairInternalCap K.scale + layers * h) ∧
      ∀ (k : ℕ) (u v : V) (F : Finset (Fin k → V)), 0 < k → k ≤ L →
        γ * (K.scale : ℝ) ^ k ≤ F.card →
        γ / 2 * (K.scale : ℝ) ^ k ≤ ((F.filter (fun f => Disjoint (pathBundles u v f) used)).card : ℝ) := by
  classical
  let C := (layers : ℝ) * ε
  have Cnonneg : 0 ≤ C := mul_nonneg (by positivity) hε
  obtain ⟨M, Mpos, schedule⟩ := schedule_dense_palette_repairs L Cnonneg Cnonneg hγ
  refine ⟨M, Mpos, ?_⟩
  intro V J _ _ _ _ K layerCount h hm hpow incident Adj noLoop edges buffer initial lower upper wanted deficit
    init total balanced limit many
  let m := K.scale
  obtain ⟨Q⟩ := exists_matched_layer_requests K deficit buffer balanced
  let n := Q.internalCount L
  have ex (r : Q.Index) : ∃ F : Finset (Fin (n r) → V),
      γ * (m : ℝ) ^ n r ≤ F.card ∧
        ∀ f ∈ F, InternalSimple (Q.source r) (Q.target r) f ∧
          IsSupportWalk Adj (Q.source r) (Q.target r) f ∧ ∀ k : Fin (n r + 1), ∀ layer,
          let e := pathEdge (Q.source r) (Q.target r) f k
          let value := initial layer e + transferFactor (Q.layer r) buffer layer * alternatingSign (Q.first r) k.val
          lower layer e ≤ value ∧ value ≤ upper layer e :=
    many (Q.layer r) r.1.property (Q.odd r) (Q.source r) (Q.target r) (Q.first r)
      (signedUnit_abs _) (Q.eligible_at r)
  choose families large fits using ex
  have len (r : Q.Index) : 2 ≤ n r ∧ n r ≤ L := by
    dsimp only [n, MatchedLayerRequests.internalCount]
    split_ifs <;> omega
  have B : ((layers * h : ℕ) : ℝ) ≤ C * (m : ℝ) ^ (2/3 : ℝ) := by
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have count : (Fintype.card Q.Index : ℝ) ≤ C * (m : ℝ) ^ (5/3 : ℝ) := by
    have base := Q.count_bound m h K.card_le_two_scale limit
    have nonneg : 0 ≤ (m : ℝ) := by positivity
    have mpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from Mpos.trans hm)
    have exp : (m : ℝ) * (m : ℝ) ^ (2/3 : ℝ) = (m : ℝ) ^ (5/3 : ℝ) := by
      calc
        _ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add mpos]; norm_num
    calc
      _ ≤ (Fintype.card J : ℝ) * m * h := by exact_mod_cast base
      _ ≤ (layers : ℝ) * m * (ε * (m : ℝ) ^ (2/3 : ℝ)) := by
        exact mul_le_mul_of_nonneg' (mul_le_mul_of_nonneg_right (by exact_mod_cast layerCount) nonneg)
          hpow (by positivity) (by positivity)
      _ = _ := by rw [← exp]; dsimp [C]; ring
  obtain ⟨f, hf, hinj, apart, cap, survive⟩ := schedule m (layers * h) hm K.card_le_two_scale count B
    n Q.source Q.target families len (fun r f hf => (fits r f hf).1)
    (fun v => (Q.endpoint_bound h limit v).trans (Nat.mul_le_mul_right _ layerCount)) large
  let used := usedBundles (fun r w => pathBundles (Q.source r) (Q.target r) w) univ f
  let vertex (r : Q.Index) := extendVertices (Q.source r) (Q.target r) (f r)
  let bundle (r : Q.Index) (j : ℕ) := s(vertex r j, vertex r (j + 1))
  have atEdge (r : Q.Index) (j : ℕ) (h : j < n r + 1) :
      bundle r j = pathEdge (Q.source r) (Q.target r) (f r) ⟨j, h⟩ := extend_pathEdge h
  have adj (r : Q.Index) (j : ℕ) (h : j < n r + 1) : Adj (vertex r j) (vertex r (j+1)) := by
    have ha := (fits r (f r) (hf r)).2.1 ⟨j, h⟩
    have he₁ : (⟨j, by omega⟩ : Fin (n r+2)) = (⟨j,h⟩ : Fin (n r+1)).castSucc := Fin.ext rfl
    have he₂ : (⟨j+1, by omega⟩ : Fin (n r+2)) = (⟨j,h⟩ : Fin (n r+1)).succ := Fin.ext rfl
    simp only [vertex, extendVertices, dif_pos (show j < n r + 2 by omega),
      dif_pos (show j + 1 < n r + 2 by omega)]
    rw [he₁, he₂]
    exact ha
  let walk (r : Q.Index) : RepairWalk (Sym2 V) V incident (Q.source r) (Q.target r) (Q.first r) (Q.last r) :=
    { stepsBeforeLast := n r
      vertex := vertex r
      bundle := bundle r
      start_eq := by simp [vertex, extendVertices, show 0 < n r + 2 by omega]
      finish_eq := by
        simp only [vertex, extendVertices, dif_pos (show n r + 1 < n r + 2 by omega)]
        have he : (⟨n r+1, by omega⟩ : Fin (n r+2)) = Fin.last (n r+1) := Fin.ext rfl
        rw [he]
        exact pathVertex_last (Q.source r) (Q.target r) (f r)
      last_eq := Q.correct_last_sign L oddL r
      loopless := fun j hj eq => noLoop _ (eq ▸ adj r j hj)
      incidence := fun j hj v => edges _ _ (adj r j hj) _
      distinct := by
        intro j hj j' hj' eq
        have hl := mem_range.mp hj
        have hr := mem_range.mp hj'
        rw [atEdge r j hl, atEdge r j' hr] at eq
        exact congrArg Fin.val (hinj r eq) }
  have memUsed (r : Q.Index) (j : ℕ) (h : j < n r + 1) : bundle r j ∈ used := by
    exact scheduled_mem_used _ univ f (mem_univ r)
      (scheduled_mem_pathBundles _ _ _ ⟨j,h⟩ (atEdge r j h).symm)
  obtain ⟨state, _, bounds, conserve, unchanged, _, degrees⟩ :=
    replay_repair_degrees univ incident Q.layer buffer Q.source Q.target Q.first Q.last walk
      initial lower upper wanted init (fun r _ => r.1.property) (fun r _ => (signedUnit_abs _).le)
      (fun r _ r' _ ne j hj j' hj' eq => by
        change bundle r j = bundle r' j' at eq
        apply disjoint_left.mp (apart r r' ne) (scheduled_mem_pathBundles _ _ _ ⟨j,hj⟩ (atEdge r j hj).symm)
        rw [eq]
        exact scheduled_mem_pathBundles _ _ _ ⟨j',hj'⟩ (atEdge r' j' hj').symm)
      (fun r _ j hj layer => by
        simpa only [walk, atEdge r j hj] using (fits r (f r) (hf r)).2.2 ⟨j, hj⟩ layer)
      total (fun j hj v => Q.endpoint_balance j hj v)
  refine ⟨state univ, used, bounds univ Subset.rfl, conserve univ Subset.rfl, degrees,
    fun j e he => unchanged univ Subset.rfl j e (fun r _ i hi eq => he (eq ▸ memUsed r i hi)), ?_, ?_⟩
  · intro v
    have hEq :
        @Inter.inter (Finset (Sym2 V)) (@Finset.instInter (Sym2 V)
          (@Sym2.instDecidableEq V (Classical.decEq V))) used (pairIncidence v) =
          used ∩ pairIncidence v := by
      ext e
      simp only [mem_inter]
    rw [← hEq]
    exact cap v
  · intro k u v F hk hkL hF
    have hs := survive k u v F hk hkL hF
    convert hs using 3
    ext g
    simp only [Finset.mem_filter, used]

#audit_mathlib_axioms exists_scheduled_palette_transfer

end Stiebitz.PaletteRepair
