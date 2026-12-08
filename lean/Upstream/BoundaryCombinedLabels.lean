import Upstream.BoundarySwitchProof
import StiebitzOverfull.BoundaryGraphRecords
import Overfull.V64SwitchCombinedLabels

/-! Strongest-link assignment and crossing bounds on the boundary edge copies. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

section Assignment

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Multigraph V E) {k : ℕ} (labels : V → Option (Fin k)) (a : ℚ) (q : ℕ)

abbrev BoundaryComponents :=
  (G.toCFS.switchGraph labels (a : ℝ) q).ConnectedComponent

noncomputable instance : Fintype (G.BoundaryComponents labels a q) := Fintype.ofFinite _

noncomputable def boundaryComponent (i : Fin k) : G.BoundaryComponents labels a q :=
  G.toCFS.combinedLabel labels (a : ℝ) q i

omit [DecidableEq V] in
theorem boundaryComponent_eq_iff (i j : Fin k) :
    G.boundaryComponent labels a q i = G.boundaryComponent labels a q j ↔
      (G.boundarySwitchGraph labels (a : ℝ) q).Reachable i j := by
  rw [boundaryComponent, boundaryComponent, Overfull.V64.Multigraph.combinedLabel_eq_iff,
    G.toCFS_switchGraph_eq]

omit [DecidableEq V] in
theorem boundaryComponent_surjective :
    Function.Surjective (G.boundaryComponent labels a q) := by
  intro C
  exact Quot.mk_surjective C

omit [DecidableEq V] in
theorem card_boundaryComponents_le :
    Fintype.card (G.BoundaryComponents labels a q) ≤ k := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_surjective _ (G.boundaryComponent_surjective labels a q)

noncomputable def boundaryAssignment (main : V → Fin k) (v : V) :
    G.BoundaryComponents labels a q :=
  G.toCFS.assigned labels (a : ℝ) q main v

omit [DecidableEq V] in
theorem boundaryAssignment_of_label (main : V → Fin k) {v : V} {i : Fin k}
    (hv : labels v = some i) :
    G.boundaryAssignment labels a q main v = G.boundaryComponent labels a q i :=
  G.toCFS.assigned_of_label labels (a : ℝ) q main hv

omit [DecidableEq V] in
theorem boundaryAssignment_of_exceptional (main : V → Fin k) {u : V}
    (hu : labels u = none) :
    G.boundaryAssignment labels a q main u = G.boundaryComponent labels a q (main u) :=
  G.toCFS.assigned_of_exceptional labels (a : ℝ) q main hu

noncomputable def boundarySetAside : Finset E := G.toCFS.setAside labels (a : ℝ) q

omit [DecidableEq V] in
theorem mem_boundarySetAside {e : E} :
    e ∈ G.boundarySetAside labels a q ↔
      ∃ i j, labels (G.tail e) = some i ∧ labels (G.head e) = some j ∧ i ≠ j ∧
        (G.boundarySwitchGraph labels (a : ℝ) q).Reachable i j := by
  unfold boundarySetAside Overfull.V64.Multigraph.setAside
  rw [mem_filter]
  change (e ∈ (univ : Finset E) ∧
      ∃ i j, labels (G.tail e) = some i ∧ labels (G.head e) = some j ∧ i ≠ j ∧
        G.boundaryComponent labels a q i = G.boundaryComponent labels a q j) ↔ _
  simp only [mem_univ, true_and, G.boundaryComponent_eq_iff]

omit [DecidableEq V] in
theorem boundarySetAside_same_assignment (main : V → Fin k)
    {e : E} (he : e ∈ G.boundarySetAside labels a q) :
    ¬ G.BoundaryCrosses (G.boundaryAssignment labels a q main) e :=
  G.toCFS.not_crossing_of_setAside labels (a : ℝ) q main he

omit [DecidableEq V] in
noncomputable def boundaryHeavyVertices (main : V → Fin k) : Finset V :=
  G.toCFS.heavyVertices labels (a : ℝ) q main

omit [DecidableEq V] in
theorem boundaryHeavyVertices_subset (main : V → Fin k) :
    G.boundaryHeavyVertices labels a q main ⊆ univ.filter fun u => labels u = none :=
  G.toCFS.heavyVertices_subset labels (a : ℝ) q main

theorem boundaryCrossingAt_eq_CFS (main : V → Fin k) (u : V) :
    (G.boundaryCrossingAt (G.boundaryAssignment labels a q main) univ u).card =
      G.toCFS.crossDegree labels (a : ℝ) q main u := by
  unfold Overfull.V64.Multigraph.crossDegree
  congr 1
  ext e
  unfold boundaryCrossingAt
  rw [mem_filter, mem_filter, Overfull.V64.Multigraph.mem_incidentEdges, G.toCFS_incident]
  simp only [mem_univ, true_and]
  rfl

/-- A strongest-link assignment yields the manuscript's exact heavy and light
bounds on the local graph with its physical edge copies. -/
theorem boundary_exists_combined_assignment {μ : ℕ} (apos : 0 < a) (half : a ≤ 1 / 2)
    (k1 : 1 ≤ k) (k5 : k ≤ 5) (hq : 0 < q)
    (full : ∀ u, labels u = none → G.degree u = q)
    (low : ∀ v, labels v ≠ none → (G.degree v : ℚ) ≤ a * q)
    (cap : G.maxMultiplicity ≤ μ)
    (small : (μ : ℚ) * (univ.filter fun v => labels v = none).card ≤ a * q) :
    ∃ main : V → Fin k,
      (∀ u j, G.boundaryLinkWeight labels q u j ≤ G.boundaryLinkWeight labels q u (main u)) ∧
      (∀ u, labels u = none → 1 / (2 * (k : ℝ)) ≤ G.boundaryLinkWeight labels q u (main u)) ∧
      (∑ u ∈ G.boundaryHeavyVertices labels a q main,
        (G.boundaryCrossingAt (G.boundaryAssignment labels a q main) univ u).card) ≤
          120000 * q ∧
      ∀ u ∉ G.boundaryHeavyVertices labels a q main,
        ((G.boundaryCrossingAt (G.boundaryAssignment labels a q main) univ u).card : ℚ) ≤
          10001 * a * q := by
  obtain ⟨main, best⟩ := G.toCFS.exists_main labels q k1
  have ha : (0 : ℝ) < a := by exact_mod_cast apos
  have ha' : (a : ℝ) ≤ 1 / 2 := by
    have h := Rat.cast_le (K := ℝ).mpr half
    norm_num at h ⊢
    exact h
  have hfull (u : V) (hu : labels u = none) : G.toCFS.degree u = q := by
    rw [G.toCFS_degree, full u hu]
  have capCFS : G.toCFS.MultiplicityLE μ := by
    intro u v
    rw [G.toCFS_multiplicity]
    exact (G.maxMultiplicity_le_iff μ).mp cap u v
  have toU (u : V) (_ : labels u = none) :
      ((G.toCFS.exceptionalCopies labels u).card : ℝ) ≤ (a : ℝ) * q := by
    have h := G.toCFS.card_exceptionalCopies_le labels capCFS u
    have hR : ((G.toCFS.exceptionalCopies labels u).card : ℝ) ≤
        (μ : ℝ) * (univ.filter fun v => labels v = none).card := by exact_mod_cast h
    exact hR.trans (by exact_mod_cast small)
  have ⟨heavy, light⟩ := G.toCFS.crossing_estimates labels (a : ℝ) q main ha ha' k1 k5 hq
    hfull toU (fun u _ => best u)
  have hlink (u : V) (i : Fin k) :
      G.toCFS.linkWeight labels q u i = G.boundaryLinkWeight labels q u i := by
    rw [Overfull.V64.Multigraph.linkWeight, G.toCFS_link_eq, boundaryLinkWeight]
  refine ⟨main, fun u j => by simpa only [hlink] using best u j, ?_, ?_, ?_⟩
  · intro u hu
    simpa only [hlink] using
      (G.toCFS.main_weight_ge labels (a : ℝ) q ha' hq k1 (hfull u hu) (toU u hu) (best u)).2
  · simp_rw [G.boundaryCrossingAt_eq_CFS]
    change (∑ u ∈ G.toCFS.heavyVertices labels (a : ℝ) q main,
      G.toCFS.crossDegree labels (a : ℝ) q main u) ≤ 120000 * q
    exact_mod_cast heavy
  · intro u hu
    by_cases hU : labels u = none
    · rw [G.boundaryCrossingAt_eq_CFS]
      exact_mod_cast light u hU hu
    · have hs : G.boundaryCrossingAt (G.boundaryAssignment labels a q main) univ u ⊆
          G.incidentEdges u := by
        intro e he
        exact G.mem_incidentEdges.mpr (mem_filter.mp he).2.1
      calc
        _ ≤ (G.degree u : ℚ) := by exact_mod_cast card_le_card hs
        _ ≤ a * q := low u hU
        _ ≤ _ := by nlinarith [mul_nonneg apos.le (Nat.cast_nonneg q : (0 : ℚ) ≤ q)]

end Assignment

section Detached

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Multigraph V E)

theorem privatized_maxMultiplicity_le (side : E → Option Bool) {μ : ℕ}
    (hμ : 1 ≤ μ) (hcap : G.maxMultiplicity ≤ μ) :
    (G.privatizeEnds side).maxMultiplicity ≤ μ := by
  let H := G.privatizeEnds side
  apply (H.maxMultiplicity_le_iff μ).mpr
  intro u v
  cases u with
  | inr f =>
      exact (H.multiplicity_le_degree _ _).trans
        ((G.privatized_private_degree_le_one side f).trans hμ)
  | inl u =>
      cases v with
      | inr f =>
          rw [H.multiplicity_comm]
          exact (H.multiplicity_le_degree _ _).trans
            ((G.privatized_private_degree_le_one side f).trans hμ)
      | inl v =>
          have hs : H.edgesBetween (.inl u) (.inl v) ⊆ G.edgesBetween u v := by
            intro e he
            have ht (w : V) (hw : H.tail e = .inl w) : G.tail e = w := by
              change (if side e = some false then (Sum.inr e : V ⊕ E) else .inl (G.tail e)) =
                .inl w at hw
              split at hw <;> simp_all
            have hh (w : V) (hw : H.head e = .inl w) : G.head e = w := by
              change (if side e = some true then (Sum.inr e : V ⊕ E) else .inl (G.head e)) =
                .inl w at hw
              split at hw <;> simp_all
            apply G.mem_edgesBetween.mpr
            rcases H.mem_edgesBetween.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact Or.inl ⟨ht _ hu, hh _ hv⟩
            · exact Or.inr ⟨ht _ hu, hh _ hv⟩
          exact (card_le_card hs).trans ((G.maxMultiplicity_le_iff μ).mp hcap u v)

variable {k q : ℕ} (labels : V → Option (Fin k)) (a : ℚ) (anchor : Fin k)

/-- Obtain the strongest-link assignment directly on the detached physical
copies from the pre-detachment estimates used by the final stages. -/
theorem boundaryDetach_exists_combined_assignment {μ : ℕ}
    (apos : 0 < a) (half : a ≤ 1 / 2) (k1 : 1 ≤ k) (k5 : k ≤ 5) (hq : 0 < q)
    (one : 1 ≤ (a : ℝ) * q) (hμ : 1 ≤ μ)
    (full : ∀ u, labels u = none → G.degree u = q)
    (low : ∀ v, labels v ≠ none → (G.degree v : ℝ) ≤ (a : ℝ) * q)
    (cap : G.maxMultiplicity ≤ μ)
    (small : (μ : ℝ) * (univ.filter fun v => labels v = none).card ≤ (a : ℝ) * q) :
    let D := G.boundaryLargeCopies labels (a := (a : ℝ)) (q := q)
    let H := G.privatizeEnds (G.boundaryDetachSide labels D)
    let lab := G.boundaryBalanceLabels labels D anchor
    ∃ main : V ⊕ E → Fin k,
      (∀ u j, H.boundaryLinkWeight lab q u j ≤ H.boundaryLinkWeight lab q u (main u)) ∧
      (∀ u, lab u = none → 1 / (2 * (k : ℝ)) ≤ H.boundaryLinkWeight lab q u (main u)) ∧
      (∑ u ∈ H.boundaryHeavyVertices lab a q main,
        (H.boundaryCrossingAt (H.boundaryAssignment lab a q main) univ u).card) ≤ 120000 * q ∧
      ∀ u ∉ H.boundaryHeavyVertices lab a q main,
        ((H.boundaryCrossingAt (H.boundaryAssignment lab a q main) univ u).card : ℚ) ≤
          10001 * a * q := by
  let D := G.boundaryLargeCopies labels (a := (a : ℝ)) (q := q)
  let H := G.privatizeEnds (G.boundaryDetachSide labels D)
  let lab := G.boundaryBalanceLabels labels D anchor
  have hs : H.BoundarySwitchHypotheses lab (a : ℝ) q :=
    G.boundaryDetach_switch_hypotheses labels anchor one k5 full low cap small
  have hubs : ∀ e ∈ D, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e :=
    G.boundaryLargeCopies_hubs labels
  have same : (univ.filter fun w => lab w = none) =
      (univ.filter fun v => labels v = none).map Function.Embedding.inl := by
    ext w
    cases w <;> simp [lab, G.boundaryBalanceLabels_none_iff labels D anchor hubs]
  apply H.boundary_exists_combined_assignment lab a q apos half k1 k5 hq hs.saturated
    (fun v hv => by exact_mod_cast hs.labelledDegree v hv) (G.privatized_maxMultiplicity_le _ hμ cap)
  rw [same, card_map]
  exact_mod_cast small

end Detached

#audit_mathlib_axioms boundary_exists_combined_assignment
#audit_mathlib_axioms boundaryDetach_exists_combined_assignment

end Stiebitz.Multigraph

