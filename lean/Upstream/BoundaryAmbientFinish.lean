import StiebitzOverfull.BoundaryAmbientZero
import StiebitzOverfull.BoundaryFinInterface
import Upstream.BoundaryFinishCrossing

/-! Transfer the final colouring on the private-leaf graph back to the
ambient statement, using its original block labels. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (F : Multigraph V E) {q k : ℕ} (O : Finset V) (labels : V → Option (Fin k))

/-- The final colouring of the exact private-leaf graph certifies the
required old block parities and covers all exceptional vertices. -/
theorem boundaryColourable_of_finLabel_colouring (hOutside : ∀ v ∉ O, labels v = none) :
    let G := F.privateLeafBoundary q O labels
    let lab := F.boundaryFinLabel (q := q) O labels
    ∀ (g : _ → Fin q) (_proper : G.ProperColoring g)
      (_covered : ∀ u, lab u = none → ∀ x, ∃ e, G.Incides u e ∧ g e = x)
      (_parity : ∀ i x, G.boundaryCoverCount lab g x i % 2 = boundaryFinTarget O labels i % 2),
      F.BoundaryColourable q O labels (exceptionalVertices O labels) := by
  let G := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  dsimp only
  intro g proper covered parity
  let C : G.ColouringOn univ q := ⟨fun e => g e, (G.onEdgesEmbedding univ).properColoring proper⟩
  have htotal : C.boundaryTotal G = g := rfl
  refine ⟨C, ?_, ?_⟩
  · intro i x
    have hblock : O.filter (fun v => labels v = some i) = labelledBlock labels i := by
      ext v
      simp only [mem_filter, labelledBlock, mem_univ, true_and, and_iff_right_iff_imp]
      intro hv
      by_contra! hn
      simp [hOutside v hn] at hv
    have hp := parity i.castSucc x
    change G.boundaryCoverCount lab g x i.castSucc % 2 = _ at hp
    rw [← htotal, C.boundaryTotal_cover G lab, F.labelledBlock_boundaryFin_castSucc O labels,
      boundaryFinTarget, Fin.lastCases_castSucc] at hp
    rw [hblock, oldLift, filter_map, card_map] at hp
    exact hp
  · intro v hv x
    have hn : lab (.inl v) = none :=
      (F.boundaryFinLabel_none_iff O labels (Sum.inl v)).mpr (mem_oldLift_inl.mpr hv)
    obtain ⟨e, he, hc⟩ := covered (.inl v) hn x
    exact C.mem_coloursAt.mpr ⟨⟨e, mem_univ e⟩, he, hc⟩

#audit_mathlib_axioms boundaryColourable_of_finLabel_colouring

set_option maxHeartbeats 1200000 in
/-- Returning the crossing witness to the private-leaf graph gives the
exact boundary conclusion on the original blocks. -/
theorem boundaryColourable_of_crossing_witness {L : Type} [DecidableEq L] {μ : ℕ}
    (hk : k ≤ 4) (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hOutside : ∀ v ∉ O, labels v = none) (hest : F.BoundaryFinEstimates O labels q μ) :
    let J := F.privateLeafBoundary q O labels
    let lab := F.boundaryFinLabel (q := q) O labels
    let a : ℝ := boundaryEdgeFraction
    let D := J.boundaryLargeCopies lab (a := a) (q := q)
    let H := J.privatizeEnds (J.boundaryDetachSide lab D)
    H.BoundaryCrossingWitness (L := L) (J.boundaryBalanceLabels lab D (Fin.last k))
      (J.boundarySwitchGraph lab a q) a q (boundaryFinTarget O labels) →
    F.BoundaryColourable q O labels (exceptionalVertices O labels) := by
  let J := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  dsimp only
  intro W
  obtain ⟨g, hp, hcovered, hparity, _⟩ := J.boundary_finish_from_crossing_witness lab (Fin.last k)
    (by omega) hμ hD hest.full hest.low hest.mult hest.small hest.fewEdges
    (boundaryFinTarget O labels) hest.rows W
  exact F.boundaryColourable_of_finLabel_colouring O labels hOutside g hp hcovered hparity

#audit_mathlib_axioms boundaryColourable_of_crossing_witness

end Stiebitz.Multigraph

namespace Stiebitz

open Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- A retained copy must meet the exterior when no seed copy survives. -/
theorem Multigraph.onEdges_meets_compl_of_disjoint_insideEdges (R : Multigraph V E)
    (seed : Finset V) (copies : Finset E) (hdis : Disjoint copies (R.insideEdges seed))
    (e : ↥copies) : (R.onEdges copies).tail e ∈ seedᶜ ∨ (R.onEdges copies).head e ∈ seedᶜ := by
  change R.tail e.val ∈ seedᶜ ∨ R.head e.val ∈ seedᶜ
  by_contra! h
  exact disjoint_left.mp hdis e.property (R.mem_insideEdges.mpr
    ⟨by simpa using h.1, by simpa using h.2⟩)

/-- The exact private-leaf boundary of an ambient instance satisfies the
quantitative hypotheses and degree rows used in the final switching step. -/
theorem boundaryAmbient_fin_estimates (R : Multigraph V E) (q μ : ℕ)
    (seed : Finset V) (copies : Finset E) {k : ℕ} (labels : V → Option (Fin k))
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hreg : R.Regular q) (hcap : R.maxMultiplicity ≤ μ)
    (hN : (R.order : ℚ) ≤ 5 * ((q : ℚ) / μ) + 19 / 4)
    (hS : ((q : ℚ) / μ) / 2 ≤ (seed.card : ℚ))
    (hdis : Disjoint copies (R.insideEdges seed))
    (hlow : ∀ v ∈ seed, ((R.onEdges copies).degree v : ℚ) ≤ boundaryTolerance * q ∧ labels v = none)
    (hsmall : ((exceptionalVertices seedᶜ labels).card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ))
    (hdense : (R.onEdges copies).BoundaryBlocksDense q labels) :
    (R.onEdges copies).BoundaryFinEstimates seedᶜ labels q μ := by
  let F := R.onEdges copies
  have hdeg : F.maxDegree ≤ q :=
    (R.onEdges_maxDegree_le copies).trans ((R.maxDegree_le_iff q).mpr fun v => (hreg v).le)
  have hmult : F.maxMultiplicity ≤ μ := (R.onEdges_maxMultiplicity_le copies).trans hcap
  have hcover := R.onEdges_meets_compl_of_disjoint_insideEdges seed copies hdis
  have hs : ∀ v ∉ seedᶜ, (F.degree v : ℚ) ≤ boundaryTolerance * q ∧ labels v = none :=
    fun v hv => hlow v (by simpa using hv)
  have hcard : (seedᶜ.card : ℚ) + seed.card = R.order := by
    exact_mod_cast (seed.card_compl_add_card : seedᶜ.card + seed.card = Fintype.card V)
  have hlarge := boundaryDegreeRatio_gt_720.trans_le hD
  have ho : (seedᶜ.card : ℚ) ≤ 5 * ((q : ℚ) / μ) := by linarith
  exact F.boundaryFin_estimates seedᶜ labels hμ hdeg hD hdense hcover
    (fun v hv => (hs v hv).1) ho hsmall (fun v hv => (hs v hv).2) hmult

#audit_mathlib_axioms boundaryAmbient_fin_estimates

omit [Fintype E] in
set_option maxHeartbeats 1200000 in
/-- The final witness certifies the ambient conclusion. -/
theorem boundaryAmbient_finish {L : Type} [DecidableEq L] (R : Multigraph V E) (q μ : ℕ)
    (seed : Finset V) (copies : Finset E) {k : ℕ} (labels : V → Option (Fin k))
    (hk : k ≤ 4) (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hOutside : ∀ v ∈ seed, labels v = none)
    (hest : (R.onEdges copies).BoundaryFinEstimates seedᶜ labels q μ) :
    let F := R.onEdges copies
    let J := F.privateLeafBoundary q seedᶜ labels
    let lab := F.boundaryFinLabel (q := q) seedᶜ labels
    let a : ℝ := boundaryEdgeFraction
    let D := J.boundaryLargeCopies lab (a := a) (q := q)
    let H := J.privatizeEnds (J.boundaryDetachSide lab D)
    H.BoundaryCrossingWitness (L := L) (J.boundaryBalanceLabels lab D (Fin.last k))
      (J.boundarySwitchGraph lab a q) a q (boundaryFinTarget seedᶜ labels) →
    F.BoundaryColourable q seedᶜ labels ∅ := by
  dsimp only
  intro W
  obtain ⟨C, hc, _⟩ := (R.onEdges copies).boundaryColourable_of_crossing_witness seedᶜ labels hk hμ hD
    (fun v hv => hOutside v (by simpa using hv)) hest W
  exact ⟨C, hc, by simp⟩

#audit_mathlib_axioms boundaryAmbient_finish

end Stiebitz
