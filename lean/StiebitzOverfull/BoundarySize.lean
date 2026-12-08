import StiebitzOverfull.BoundaryScale

/-! Degree and total-copy bounds for the boundary graph in Appendix B. -/

namespace Stiebitz

theorem one_le_boundaryEdgeFraction_mul_budget {q μ : ℕ} (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ) : 1 ≤ boundaryEdgeFraction * (q : ℚ) := by
  have hM : (1 : ℚ) ≤ ((boundaryRecordLimit : ℚ) + 1) ^ 2 := by
    have h : (0 : ℚ) ≤ (boundaryRecordLimit : ℚ) := by positivity
    nlinarith [sq_nonneg (boundaryRecordLimit : ℚ)]
  have hμ' : (1 : ℚ) ≤ (μ : ℚ) := by exact_mod_cast hμ
  calc
    _ ≤ 10 ^ 9 * ((boundaryRecordLimit : ℚ) + 1) ^ 2 / boundaryReserveFraction := by
      apply (le_div_iff₀ boundaryReserveFraction_pos).mpr
      nlinarith [boundaryReserveFraction_le_one]
    _ = boundaryEdgeFraction * boundaryDegreeRatio := by
      unfold boundaryDegreeRatio
      field_simp [boundaryEdgeFraction_pos.ne', boundaryReserveFraction_pos.ne']
    _ ≤ boundaryEdgeFraction * ((q : ℚ) / μ) :=
      mul_le_mul_of_nonneg_left hD boundaryEdgeFraction_pos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg q) hμ') boundaryEdgeFraction_pos.le

end Stiebitz

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (F : Multigraph V E)

omit [DecidableEq E] in
/-- A vertex without attached leaves keeps its original degree. -/
theorem withPrivateLeaves_degree_outside (q : ℕ) (O : Finset V) {v : V} (hv : v ∉ O) :
    (F.withPrivateLeaves q O).degree (.inl v) = F.degree v := by
  have hz (w : F.PrivateLeaves q O) : F.privateLeafSlot q O v w = 0 := by
    unfold privateLeafSlot
    split
    · rename_i hw
      obtain ⟨x, i⟩ := w
      change x = v at hw
      subst x
      exact Fin.elim0 (Fin.cast (by simp [hv]) i)
    · rfl
  rw [withPrivateLeaves, F.joinWithSlots_degree_old]
  simp [hz]

/-- Removing the internal copies of the block reduces a saturated vertex's
boundary degree by at least its original degree inside that block. -/
theorem privateLeafBoundary_block_degree_add_le {q : ℕ} (O : Finset V) {k : ℕ}
    (labels : V → Option (Fin k)) (hd : F.maxDegree ≤ q) {i : Fin k} {v : V} (hv : v ∈ O) :
    (F.privateLeafBoundary q O labels).degree (.inl v) +
      (F.onEdges (F.insideEdges (labelledBlock labels i))).degree v ≤ q := by
  classical
  let K := F.withPrivateLeaves q O
  let b := K.boundaryCopies (Sum.elim labels (fun _ => none))
  let A := F.incidentEdges v ∩ F.insideEdges (labelledBlock labels i)
  have hA : A.map (Function.Embedding.inl : E ↪ PrivateLeafCopies F q O) ⊆
      K.incidentEdges (.inl v) \ b := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := mem_map.mp ha
    apply mem_sdiff.mpr
    obtain ⟨hinc, hins⟩ := mem_inter.mp he
    constructor
    · have h := F.mem_incidentEdges.mp hinc
      apply K.mem_incidentEdges.mpr
      rcases h with h | h
      · exact Or.inl (congrArg Sum.inl h)
      · exact Or.inr (congrArg Sum.inl h)
    · intro hb
      unfold b boundaryCopies at hb
      simp only [mem_filter, mem_univ, true_and] at hb
      obtain ⟨ht, hh⟩ := F.mem_insideEdges.mp hins
      exact hb ⟨i, (mem_filter.mp ht).2, (mem_filter.mp hh).2⟩
  have hcard := card_le_card hA
  rw [card_map] at hcard
  dsimp [A] at hcard
  have hsplit := card_sdiff_add_card_inter (K.incidentEdges (.inl v)) b
  change _ = K.degree (.inl v) at hsplit
  rw [F.withPrivateLeaves_degree_old O hd hv] at hsplit
  change (K.onEdges b).degree (.inl v) + (F.onEdges _).degree v ≤ q
  rw [K.onEdges_degree, F.onEdges_degree]
  omega

omit [Fintype V] in
/-- Each edge of a graph with vertex cover `A` is counted at least once
in the sum of degrees over `A`. -/
theorem card_edges_le_sum_over_cover (A : Finset V)
    (hA : ∀ e, F.tail e ∈ A ∨ F.head e ∈ A) :
    Fintype.card E ≤ ∑ v ∈ A, F.degree v := by
  have hu : (univ : Finset E) = A.biUnion F.incidentEdges := by
    ext e
    constructor
    · intro _
      rcases hA e with h | h
      · exact mem_biUnion.mpr ⟨F.tail e, h, F.mem_incidentEdges.mpr (Or.inl rfl)⟩
      · exact mem_biUnion.mpr ⟨F.head e, h, F.mem_incidentEdges.mpr (Or.inr rfl)⟩
    · exact fun _ => mem_univ e
  rw [← card_univ, hu]
  exact card_biUnion_le

omit [DecidableEq E] in
private theorem boundary_cover (q : ℕ) (O : Finset V) {k : ℕ} (labels : V → Option (Fin k))
    (hO : ∀ e, F.tail e ∈ O ∨ F.head e ∈ O)
    (e : ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none)))) :
    (F.privateLeafBoundary q O labels).tail e ∈ oldLift O (F.PrivateLeaves q O) ∨
      (F.privateLeafBoundary q O labels).head e ∈ oldLift O (F.PrivateLeaves q O) := by
  suffices h : ∀ a : PrivateLeafCopies F q O,
      (F.withPrivateLeaves q O).tail a ∈ oldLift O (F.PrivateLeaves q O) ∨
        (F.withPrivateLeaves q O).head a ∈ oldLift O (F.PrivateLeaves q O) from h e.val
  intro a
  rcases a with x | (i | s)
  · change Sum.inl (F.tail x) ∈ oldLift O _ ∨ Sum.inl (F.head x) ∈ oldLift O _
    simpa [oldLift] using hO x
  · exact isEmptyElim i
  · refine Or.inl ?_
    have hv : s.2.1.1 = s.1 := by
      by_contra hn
      have hs := s.2.2.isLt
      simp [privateLeafSlot, hn] at hs
    have hmem : s.2.1.1 ∈ O := by
      by_contra hn
      have hl := s.2.1.2.isLt
      simp [hn] at hl
    change Sum.inl s.1 ∈ oldLift O _
    have hv' : s.1 ∈ O := hv ▸ hmem
    simpa [oldLift] using hv'

/-- Exact edge-copy bound corresponding to Appendix B's initial boundary
size estimate. `O` covers the original edges in both boundary variants. -/
theorem privateLeafBoundary_edge_count {q : ℕ} (O : Finset V) {k : ℕ}
    (labels : V → Option (Fin k)) (hd : F.maxDegree ≤ q) (hDense : F.BoundaryBlocksDense q labels)
    (hO : ∀ e, F.tail e ∈ O ∨ F.head e ∈ O) :
    (Fintype.card ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))) : ℚ) ≤
      ((exceptionalVertices O labels).card : ℚ) * q + (O.card : ℚ) * (boundaryTolerance * q) := by
  classical
  let J := F.privateLeafBoundary q O labels
  have hcount := J.card_edges_le_sum_over_cover (oldLift O (F.PrivateLeaves q O))
    (F.boundary_cover q O labels hO)
  have hsum : Fintype.card ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))) ≤
      ∑ v ∈ O, J.degree (.inl v) := by
    simpa [oldLift] using hcount
  have hnon : 0 ≤ boundaryTolerance * (q : ℚ) := by
    unfold boundaryTolerance
    positivity [boundaryEdgeFraction_pos]
  have hpoint (v : V) (hv : v ∈ O) : (J.degree (.inl v) : ℚ) ≤
      (if labels v = none then (q : ℚ) else 0) + boundaryTolerance * q := by
    rcases hl : labels v with _ | i
    · have hdeg : J.degree (.inl v) ≤ q := ((F.withPrivateLeaves q O).onEdges_degree_le _ (.inl v)).trans_eq
          (F.withPrivateLeaves_degree_old O hd hv)
      exact (Nat.cast_le.mpr hdeg).trans (le_add_of_nonneg_right hnon)
    · have hdeg := F.privateLeafBoundary_block_degree_add_le O labels hd (i := i) hv
      have hin := hDense i v (mem_filter.mpr ⟨mem_univ _, hl⟩)
      push_cast at hdeg ⊢
      simp only [zero_add]
      have hdeg' : (J.degree (.inl v) : ℚ) +
          ((F.onEdges (F.insideEdges (labelledBlock labels i))).degree v : ℚ) ≤ q := by
        exact_mod_cast hdeg
      linarith
  have hsum' := sum_le_sum (fun v hv => hpoint v hv)
  rw [sum_add_distrib, ← sum_filter] at hsum'
  change (∑ v ∈ O, (J.degree (.inl v) : ℚ)) ≤
      (∑ _v ∈ exceptionalVertices O labels, (q : ℚ)) + ∑ _v ∈ O, boundaryTolerance * q at hsum'
  simp only [sum_const, nsmul_eq_mul] at hsum'
  exact (by exact_mod_cast hsum : _ ≤ ∑ v ∈ O, (J.degree (.inl v) : ℚ)).trans hsum'

/-- The rational multiplicity and copy-count bounds stated in
the boundary-size display. -/
theorem privateLeafBoundary_size_bounds {q μ : ℕ} (O : Finset V) {k : ℕ}
    (labels : V → Option (Fin k)) (hμ : 1 ≤ μ) (hd : F.maxDegree ≤ q)
    (hDense : F.BoundaryBlocksDense q labels) (hO : ∀ e, F.tail e ∈ O ∨ F.head e ∈ O)
    (hOrder : (O.card : ℚ) ≤ 5 * ((q : ℚ) / μ))
    (hException : ((exceptionalVertices O labels).card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ)) :
    (μ : ℚ) * ((exceptionalVertices O labels).card : ℚ) ≤ boundaryEdgeFraction * q ∧
    (Fintype.card ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))) : ℚ) ≤
      boundaryEdgeFraction * (q : ℚ) ^ 2 / μ := by
  have hμpos : (0 : ℚ) < μ := by exact_mod_cast (show 0 < μ by omega)
  have hα : 0 ≤ boundaryTolerance := by unfold boundaryTolerance; positivity [boundaryEdgeFraction_pos]
  refine ⟨?_, (F.privateLeafBoundary_edge_count O labels hd hDense hO).trans ?_⟩
  · calc
      _ ≤ (μ : ℚ) * (boundaryTolerance * ((q : ℚ) / μ)) :=
        mul_le_mul_of_nonneg_left hException hμpos.le
      _ = boundaryTolerance * q := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg q)
        unfold boundaryTolerance
        linarith [boundaryEdgeFraction_pos]
  · calc
      _ ≤ (boundaryTolerance * ((q : ℚ) / μ)) * q +
          (5 * ((q : ℚ) / μ)) * (boundaryTolerance * q) :=
        add_le_add (mul_le_mul_of_nonneg_right hException (Nat.cast_nonneg q))
          (mul_le_mul_of_nonneg_right hOrder (mul_nonneg hα (Nat.cast_nonneg q)))
      _ = _ := by unfold boundaryTolerance; ring

omit [DecidableEq E] in
/-- Every nonexceptional original vertex and every private leaf has small
boundary degree, with the same small-degree premise on the ambient seed. -/
theorem privateLeafBoundary_nonexceptional_degree {q : ℕ} (O : Finset V) {k : ℕ}
    (labels : V → Option (Fin k)) (hd : F.maxDegree ≤ q) (hDense : F.BoundaryBlocksDense q labels)
    (hO : ∀ v ∉ O, (F.degree v : ℚ) ≤ boundaryTolerance * q)
    (hq : 1 ≤ boundaryEdgeFraction * (q : ℚ)) {v : V ⊕ F.PrivateLeaves q O}
    (hv : ∀ w ∈ exceptionalVertices O labels, Sum.inl w ≠ v) :
    ((F.privateLeafBoundary q O labels).degree v : ℚ) ≤ boundaryEdgeFraction * q := by
  classical
  let K := F.withPrivateLeaves q O
  let b := K.boundaryCopies (Sum.elim labels (fun _ => none))
  have hsub : boundaryTolerance * (q : ℚ) ≤ boundaryEdgeFraction * q := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg q)
    unfold boundaryTolerance
    linarith [boundaryEdgeFraction_pos]
  cases v with
  | inr w =>
    have hle : (K.onEdges b).degree (.inr w) ≤ 1 :=
      (K.onEdges_degree_le b _).trans_eq (F.withPrivateLeaves_degree_leaf q O w)
    exact (by exact_mod_cast hle : ((K.onEdges b).degree (.inr w) : ℚ) ≤ 1).trans hq
  | inl w =>
    by_cases hw : w ∈ O
    · have hnot : labels w ≠ none := fun hn => hv w (mem_filter.mpr ⟨hw, hn⟩) rfl
      cases hl : labels w with
      | none => exact (hnot hl).elim
      | some i =>
        have hdegree := F.privateLeafBoundary_block_degree_add_le O labels hd (i := i) hw
        have hdegree' : ((K.onEdges b).degree (.inl w) : ℚ) +
            ((F.onEdges (F.insideEdges (labelledBlock labels i))).degree w : ℚ) ≤ q := by
          exact_mod_cast hdegree
        have hin := hDense i w (mem_filter.mpr ⟨mem_univ _, hl⟩)
        exact (by linarith : ((K.onEdges b).degree (.inl w) : ℚ) ≤ boundaryTolerance * q).trans hsub
    · have hle := (K.onEdges_degree_le b (.inl w)).trans_eq (F.withPrivateLeaves_degree_outside q O hw)
      exact (Nat.cast_le.mpr hle).trans ((hO w hw).trans hsub)

/-- The three estimates in the Appendix B boundary-size display, for the
basic case or the ambient case with the same exterior hypotheses. -/
theorem privateLeafBoundary_size_display {q μ : ℕ} (O : Finset V) {k : ℕ}
    (labels : V → Option (Fin k)) (hμ : 1 ≤ μ) (hd : F.maxDegree ≤ q)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hDense : F.BoundaryBlocksDense q labels) (hCover : ∀ e, F.tail e ∈ O ∨ F.head e ∈ O)
    (hSmall : ∀ v ∉ O, (F.degree v : ℚ) ≤ boundaryTolerance * q)
    (hOrder : (O.card : ℚ) ≤ 5 * ((q : ℚ) / μ))
    (hException : ((exceptionalVertices O labels).card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ)) :
    (μ : ℚ) * ((exceptionalVertices O labels).card : ℚ) ≤ boundaryEdgeFraction * q ∧
    (∀ v : V ⊕ F.PrivateLeaves q O, (∀ w ∈ exceptionalVertices O labels, Sum.inl w ≠ v) →
        ((F.privateLeafBoundary q O labels).degree v : ℚ) ≤ boundaryEdgeFraction * q) ∧
    (Fintype.card ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))) : ℚ) ≤
      boundaryEdgeFraction * (q : ℚ) ^ 2 / μ := by
  obtain ⟨h₁, h₃⟩ := F.privateLeafBoundary_size_bounds O labels hμ hd hDense hCover hOrder hException
  exact ⟨h₁, fun _ h => F.privateLeafBoundary_nonexceptional_degree O labels hd hDense hSmall
    (one_le_boundaryEdgeFraction_mul_budget hμ hD) h, h₃⟩

end Stiebitz.Multigraph
