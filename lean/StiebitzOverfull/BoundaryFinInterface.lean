import StiebitzOverfull.BoundaryInitialTargets
import StiebitzOverfull.BoundarySize
import StiebitzOverfull.AxiomAudit

/-! The labels used by the switching proof on the original private-leaf
boundary. The extra label contains the ambient vertices and the leaves. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (F : Multigraph V E) {q μ k : ℕ} (O : Finset V) (labels : V → Option (Fin k))

theorem boundaryFinLabel_none_iff (w : V ⊕ F.PrivateLeaves q O) :
    F.boundaryFinLabel (q := q) O labels w = none ↔
      w ∈ oldLift (exceptionalVertices O labels) (F.PrivateLeaves q O) := by
  cases w with
  | inl v =>
    by_cases hv : v ∈ O <;> cases hl : labels v <;>
      simp [boundaryFinLabel, boundaryFullLabel, exceptionalVertices, hv, hl]
  | inr v => simp [boundaryFinLabel, boundaryFullLabel]

/-- Using the extra leaf/ambient label does not remove any new boundary
copies when every original edge meets the exterior and the ambient vertices
carry no original block label. -/
theorem boundaryFin_copies_eq
    (hCover : ∀ e, F.tail e ∈ O ∨ F.head e ∈ O)
    (hOutside : ∀ v ∉ O, labels v = none) :
    (F.withPrivateLeaves q O).boundaryCopies (F.boundaryFinLabel O labels) =
      (F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none)) := by
  ext e
  simp only [boundaryCopies, mem_filter, mem_univ, true_and]
  apply not_congr
  rcases e with f | (f | slot)
  · change
      (∃ i, F.boundaryFinLabel O labels (.inl (F.tail f)) = some i ∧
        F.boundaryFinLabel O labels (.inl (F.head f)) = some i) ↔
      (∃ i, labels (F.tail f) = some i ∧ labels (F.head f) = some i)
    by_cases ht : F.tail f ∈ O
    · by_cases hh : F.head f ∈ O
      · cases hu : labels (F.tail f) <;> cases hv : labels (F.head f) <;>
          simp [boundaryFinLabel, boundaryFullLabel, ht, hh, hu, hv]
      · have hn := hOutside _ hh
        cases hu : labels (F.tail f) with
        | none => simp [boundaryFinLabel, boundaryFullLabel, ht, hh, hu, hn]
        | some i =>
          have hne := (Fin.castSucc_lt_last i).ne
          simp [boundaryFinLabel, boundaryFullLabel, ht, hh, hu, hn, hne.symm]
    · have hh := (hCover f).resolve_left ht
      have hn := hOutside _ ht
      cases hv : labels (F.head f) with
      | none => simp [boundaryFinLabel, boundaryFullLabel, ht, hh, hn, hv]
      | some i =>
        have hne := (Fin.castSucc_lt_last i).ne
        simp [boundaryFinLabel, boundaryFullLabel, ht, hh, hn, hv, hne]
  · exact isEmptyElim f
  · have hv : slot.2.1.1 = slot.1 := by
      by_contra hn
      have hlt := slot.2.2.isLt
      simp [privateLeafSlot, hn] at hlt
    have ho : slot.2.1.1 ∈ O := by
      by_contra hn
      have hlt := slot.2.1.2.isLt
      simp [hn] at hlt
    have ht : slot.1 ∈ O := hv ▸ ho
    change
      (∃ i, F.boundaryFinLabel O labels (.inl slot.1) = some i ∧
        F.boundaryFinLabel O labels (.inr slot.2.1) = some i) ↔
      (∃ i, labels slot.1 = some i ∧ (none : Option (Fin k)) = some i)
    cases hu : labels slot.1 with
    | none => simp [boundaryFinLabel, boundaryFullLabel, ht, hu]
    | some i =>
      have hne := (Fin.castSucc_lt_last i).ne
      simp [boundaryFinLabel, boundaryFullLabel, ht, hu, hne.symm]

/-- An exceptional vertex loses no incidences when the block interiors are
discarded. -/
theorem privateLeafBoundary_degree_exceptional (hd : F.maxDegree ≤ q) {v : V}
    (hv : v ∈ exceptionalVertices O labels) :
    (F.privateLeafBoundary q O labels).degree (.inl v) = q := by
  let K := F.withPrivateLeaves q O
  let lab : V ⊕ F.PrivateLeaves q O → Option (Fin k) := Sum.elim labels (fun _ => none)
  have ho : v ∈ O := (mem_filter.mp hv).1
  have hvn : labels v = none := (mem_filter.mp hv).2
  have hsub : K.incidentEdges (.inl v) ⊆ K.boundaryCopies lab := by
    intro e he
    have hi := K.mem_incidentEdges.mp he
    simp only [boundaryCopies, mem_filter, mem_univ, true_and]
    rintro ⟨i, ht, hh⟩
    rcases hi with hi | hi
    · rw [hi] at ht
      simp [lab, hvn] at ht
    · rw [hi] at hh
      simp [lab, hvn] at hh
  change (K.onEdges (K.boundaryCopies lab)).degree (.inl v) = q
  rw [K.onEdges_degree, Finset.inter_eq_left.mpr hsub, ← degree]
  exact F.withPrivateLeaves_degree_old O hd ho

/-- Attaching private leaves preserves the multiplicity upper bound. -/
theorem privateLeafBoundary_maxMultiplicity_le (hμ : 1 ≤ μ) (hcap : F.maxMultiplicity ≤ μ) :
    (F.privateLeafBoundary q O labels).maxMultiplicity ≤ μ := by
  apply (F.withPrivateLeaves q O).onEdges_maxMultiplicity_le _ |>.trans
  unfold withPrivateLeaves
  apply F.joinWithSlots_maxMultiplicity_le _ _ hcap
  · apply (maxMultiplicity_le_iff _ _).mpr
    intro u v
    simp [multiplicity, edgesBetween]
  · intro u w
    unfold privateLeafSlot
    split <;> omega

#audit_mathlib_axioms boundaryFinLabel_none_iff
#audit_mathlib_axioms boundaryFin_copies_eq
#audit_mathlib_axioms privateLeafBoundary_degree_exceptional
#audit_mathlib_axioms privateLeafBoundary_maxMultiplicity_le



/-- The six properties used by the final switching and restoration theorems,
stated on the fixed private-leaf boundary and its exact labels. -/
structure BoundaryFinEstimates (q μ : ℕ) : Prop where
  full : ∀ u, F.boundaryFinLabel (q := q) O labels u = none →
    (F.privateLeafBoundary q O labels).degree u = q
  low : ∀ v, F.boundaryFinLabel (q := q) O labels v ≠ none →
    ((F.privateLeafBoundary q O labels).degree v : ℝ) ≤ (boundaryEdgeFraction : ℝ) * q
  mult : (F.privateLeafBoundary q O labels).maxMultiplicity ≤ μ
  small : (μ : ℝ) * (univ.filter fun v => F.boundaryFinLabel (q := q) O labels v = none).card ≤
    (boundaryEdgeFraction : ℝ) * q
  fewEdges : (μ : ℝ) *
      Fintype.card ↥((F.withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none))) ≤
    (boundaryEdgeFraction : ℝ) * (q : ℝ)^2
  rows : ∀ i,
    (∑ v ∈ labelledBlock (F.boundaryFinLabel (q := q) O labels) i,
      (F.privateLeafBoundary q O labels).degree v) % 2 = (q * boundaryFinTarget O labels i) % 2

/-- The original exterior hypotheses furnish every structural estimate needed
for returning the large connections and splitting the merged labels. -/
theorem boundaryFin_estimates (hμ : 1 ≤ μ) (hd : F.maxDegree ≤ q)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hDense : F.BoundaryBlocksDense q labels) (hCover : ∀ e, F.tail e ∈ O ∨ F.head e ∈ O)
    (hSmall : ∀ v ∉ O, (F.degree v : ℚ) ≤ boundaryTolerance * q)
    (hOrder : (O.card : ℚ) ≤ 5 * ((q : ℚ) / μ))
    (hException : ((exceptionalVertices O labels).card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ))
    (hOutside : ∀ v ∉ O, labels v = none) (hcap : F.maxMultiplicity ≤ μ) :
    F.BoundaryFinEstimates O labels q μ := by
  obtain ⟨hs, hl, hn⟩ := F.privateLeafBoundary_size_display O labels hμ hd hD hDense hCover hSmall
    hOrder hException
  have hnone : (univ.filter fun v => F.boundaryFinLabel (q := q) O labels v = none) =
      oldLift (exceptionalVertices O labels) (F.PrivateLeaves q O) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, F.boundaryFinLabel_none_iff]
  refine ⟨?_, ?_, F.privateLeafBoundary_maxMultiplicity_le O labels hμ hcap, ?_, ?_, ?_⟩
  · intro u hu
    have hu' := (F.boundaryFinLabel_none_iff O labels u).mp hu
    unfold oldLift at hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu'
    exact F.privateLeafBoundary_degree_exceptional O labels hd hv
  · intro v hv
    have hv' : ∀ w ∈ exceptionalVertices O labels, Sum.inl w ≠ v := by
      intro w hw he
      subst v
      exact hv ((F.boundaryFinLabel_none_iff O labels (.inl w)).mpr (mem_oldLift_inl.mpr hw))
    exact_mod_cast hl v hv'
  · rw [hnone, oldLift, Finset.card_map]
    exact_mod_cast hs
  · have hμ' : 0 < (μ : ℚ) := by exact_mod_cast (show 0 < μ by omega)
    have h := (le_div_iff₀ hμ').mp hn
    rw [mul_comm] at h
    exact_mod_cast h
  · intro i
    have h := F.boundaryFin_degree_row_parity O labels hd i
    dsimp only at h
    unfold boundaryGraph at h
    rw [F.boundaryFin_copies_eq O labels hCover hOutside] at h
    exact h

#audit_mathlib_axioms boundaryFin_estimates

end Stiebitz.Multigraph
