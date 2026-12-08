import Upstream.BoundaryInitialInsertion
import Upstream.BoundaryInitialParityBridge
import Upstream.BoundaryAmbientFinish

/-! Initial insertion on the actual private-leaf boundary, with the same
copy set and detached labels used in the switching proof. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E) {q k : ℕ} (labels : V → Option (Fin k))

/-- A proper colouring satisfying the prescribed label targets for every
unmarked colour. The marked palette has size at most three. -/
def BoundaryInitialReady (q : ℕ) (target : Fin k → ℕ) : Prop :=
  ∃ c : E → Fin q, G.ProperColoring c ∧ ∃ marked : Finset (Fin q),
    marked.card ≤ 3 ∧ (∀ u, labels u = none → ∀ x, ∃ e, G.Incides u e ∧ c e = x) ∧
      ∀ i x, x ∉ marked → G.boundaryCoverCount labels c x i % 2 = target i % 2

noncomputable abbrev boundaryPartialCopies (A : Finset E) : Finset ↥(G.boundaryCopies labels) :=
  univ.filter (fun e => e.val ∈ A)

omit [Fintype V] [DecidableEq V] in
private theorem mem_boundaryPartialCopies {A : Finset E} {e : ↥(G.boundaryCopies labels)} :
    e ∈ G.boundaryPartialCopies labels A ↔ e.val ∈ A := by
  simp [boundaryPartialCopies]

variable (D : Finset ↥(G.boundaryCopies labels)) (anchor : Fin k)

set_option maxHeartbeats 1200000 in
/-- Restriction to the boundary and privatization of large-link endpoints
preserve each retained copy's colour and the colour parity at each label. -/
theorem boundary_detached_partial_colouring
    (hubs : ∀ e ∈ D, ∃ u j, labels u = none ∧ (G.boundaryGraph labels).BoundaryLink labels u j e)
    {A : Finset E} (C : G.ColouringOn A q) :
    let J := G.boundaryGraph labels
    let H := J.privatizeEnds (J.boundaryDetachSide labels D)
    let lab := J.boundaryBalanceLabels labels D anchor
    let B := G.boundaryPartialCopies labels A
    ∃ c : H.ColouringOn B q,
      (∀ i x, c.coveredCount x (labelledBlock lab i) % 2 =
        C.coveredCount x (labelledBlock labels i) % 2) ∧
      ∀ v, labels v = none → C.coloursAt v ⊆ c.coloursAt (.inl v) := by
  let J := G.boundaryGraph labels
  let side := J.boundaryDetachSide labels D
  let H := J.privatizeEnds side
  let lab := J.boundaryBalanceLabels labels D anchor
  let B := G.boundaryPartialCopies labels A
  let pred (e : ↥B) : ↥A := ⟨e.val.val, (G.mem_boundaryPartialCopies labels).mp e.property⟩
  let c : H.ColouringOn B q := ⟨C.colour ∘ pred, by
    intro e f hne hadj hc
    obtain ⟨w, he, hf⟩ := hadj
    cases w with
    | inl v =>
      have hne' : pred e ≠ pred f := fun h => hne (Subtype.ext (Subtype.ext
        (congrArg (fun a : ↥A => a.val) h)))
      have hei : (G.onEdges A).Incides v (pred e) :=
        ((J.boundaryDetach_inl_incides_iff labels D hubs v e.val).mp he).1
      have hfi : (G.onEdges A).Incides v (pred f) :=
        ((J.boundaryDetach_inl_incides_iff labels D hubs v f.val).mp hf).1
      exact C.proper hne' ⟨v, hei, hfi⟩ hc
    | inr w =>
      exact hne (Subtype.ext ((card_le_one.mp (J.privatized_private_degree_le_one side w))
        e.val (H.mem_incidentEdges.mpr he) f.val (H.mem_incidentEdges.mpr hf)))⟩
  refine ⟨c, ?_, ?_⟩
  · intro i x
    apply C.covered_parity_of_cut_transfer c (Function.Embedding.subtype _) _ _ x
    · intro e
      have he := J.boundaryDetach_endpoint_labels labels D anchor hubs e
      change lab (H.tail e) = labels (G.tail e.val) ∧ lab (H.head e) = labels (G.head e.val) at he
      simp only [H.mem_cutEdges, G.mem_cutEdges, labelledBlock, mem_filter, mem_univ, true_and,
        Function.Embedding.subtype_apply]
      change lab (H.tail e) = some i ∧ lab (H.head e) ≠ some i ∨
        lab (H.tail e) ≠ some i ∧ lab (H.head e) = some i ↔ _
      rw [he.1, he.2]
    · intro e he
      have hs := G.cut_subset_boundaryCopies labels (labelledBlock labels i) (by
        intro u v j hu hv
        simp only [labelledBlock, mem_filter, mem_univ, true_and, hu, hv])
      exact ⟨⟨e, hs he⟩, rfl⟩
    · intro e
      constructor
      · rintro ⟨he, hc⟩
        exact ⟨(G.mem_boundaryPartialCopies labels).mp he, hc⟩
      · rintro ⟨he, hc⟩
        exact ⟨(G.mem_boundaryPartialCopies labels).mpr he, hc⟩
  · intro v hv x hx
    obtain ⟨e, he, hcol⟩ := C.mem_coloursAt.mp hx
    have hb : e.val ∈ G.boundaryCopies labels := by
      simp only [boundaryCopies, mem_filter, mem_univ, true_and]
      rintro ⟨i, ht, hh⟩
      rcases he with he | he
      · simp [he, hv] at ht
      · simp [he, hv] at hh
    let f : ↥(G.boundaryCopies labels) := ⟨e.val, hb⟩
    have hf : f ∈ B := (G.mem_boundaryPartialCopies labels).mpr e.property
    exact c.mem_coloursAt.mpr ⟨⟨f, hf⟩,
      (J.boundaryDetach_inl_incides_iff labels D hubs v f).mpr ⟨he, Or.inl hv⟩, hcol⟩

#audit_mathlib_axioms boundary_detached_partial_colouring

set_option maxHeartbeats 1200000 in
/-- Either the erased copy is internal to a block, or the checked insertion
extends the actual restricted, detached colouring with one extra mark. -/
theorem boundary_ready_from_erased_copy {μ : ℕ} (hμ : 1 ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hubs : ∀ e ∈ D, ∃ u j, labels u = none ∧ (G.boundaryGraph labels).BoundaryLink labels u j e)
    (e : E) (C : G.ColouringOn (univ.erase e) q) (marked : Finset (Fin q)) (target : Fin k → ℕ)
    (hmarked : marked.card ≤ 2)
    (hsat : ∀ u, labels u = none → ∀ x ∉ marked, x ∈ C.coloursAt u)
    (hparity : ∀ i x, x ∉ marked → C.coveredCount x (labelledBlock labels i) % 2 = target i % 2) :
    let J := G.boundaryGraph labels
    let H := J.privatizeEnds (J.boundaryDetachSide labels D)
    let lab := J.boundaryBalanceLabels labels D anchor
    H.BoundarySwitchHypotheses lab (boundaryEdgeFraction : ℝ) q →
    H.BoundaryInitialReady lab q target := by
  let J := G.boundaryGraph labels
  let H := J.privatizeEnds (J.boundaryDetachSide labels D)
  let lab := J.boundaryBalanceLabels labels D anchor
  let B := G.boundaryPartialCopies labels (univ.erase e)
  dsimp only
  intro hswitch
  obtain ⟨c, hp, hkeep⟩ := G.boundary_detached_partial_colouring labels D anchor hubs C
  have hunmarked (i x) (hx : x ∉ marked) :
      c.coveredCount x (labelledBlock lab i) % 2 = target i % 2 :=
    (hp i x).trans (hparity i x hx)
  have hkeep' (w) (hw : lab w = none) (x) (hx : x ∉ marked) : x ∈ c.coloursAt w := by
    obtain ⟨v, rfl, hv⟩ := (J.boundaryBalanceLabels_none_iff labels D anchor hubs w).mp hw
    exact hkeep v hv (hsat v hv x hx)
  by_cases he : e ∈ G.boundaryCopies labels
  · let f : ↥(G.boundaryCopies labels) := ⟨e, he⟩
    have hB : B = univ.erase f := by
      ext a
      simp only [B, G.mem_boundaryPartialCopies, mem_erase, mem_univ, and_true]
      change a.val ≠ f.val ↔ a ≠ f
      exact not_congr (Subtype.ext_iff : a = f ↔ a.val = f.val).symm
    let d : H.ColouringOn (univ.erase f) q := hB ▸ c
    have hsame (w) : d.coloursAt w = c.coloursAt w := ColouringOn.coloursAt_transport hB c w
    obtain ⟨g, hg, marked', _, hcount, hcovered, hpar⟩ :=
      H.initial_boundary_colouring_after_detachment lab hμ hD hswitch f d marked target hmarked
        (fun u hu _ x hx => by
          by_contra hn
          exact hx ((hsame u).symm ▸ hkeep' u hu x hn))
        (fun i x hx => by
          unfold ColouringOn.coveredCount
          simp_rw [hsame]
          exact hunmarked i x hx)
    exact ⟨g, hg, marked', hcount, hcovered, hpar⟩
  · have hB : B = univ := by
      ext a
      simp only [B, G.mem_boundaryPartialCopies, mem_erase, mem_univ, and_true, iff_true]
      exact fun h => he (h ▸ a.property)
    let d : H.ColouringOn univ q := hB ▸ c
    have hsame (w) : d.coloursAt w = c.coloursAt w := ColouringOn.coloursAt_transport hB c w
    refine ⟨d.boundaryTotal H, d.boundaryTotal_proper H, marked, hmarked.trans (by omega), ?_, ?_⟩
    · intro w hw x
      have hdegree : (H.onEdges (univ : Finset ↥(G.boundaryCopies labels))).degree w = q := by
        rw [H.onEdges_degree, inter_univ, ← degree]
        exact hswitch.saturated w hw
      obtain ⟨a, ha, hx⟩ := d.mem_coloursAt.mp (d.coverage_of_full_degree hdegree x)
      exact ⟨a, ha, hx⟩
    · intro i x hx
      rw [d.boundaryTotal_cover H lab]
      simp_rw [hsame]
      exact hunmarked i x hx

#audit_mathlib_axioms boundary_ready_from_erased_copy

set_option maxHeartbeats 1500000 in
/-- A colouring of (F-e) extends and restricts to the actual private-leaf
boundary, and the three-mark bound holds after detaching the large links. -/
theorem privateLeafBoundary_initial_ready {μ : ℕ} (O : Finset V) (labels : V → Option (Fin k))
    (hk : k ≤ 4) (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hdeg : G.maxDegree ≤ q) (hcover : ∀ e, G.tail e ∈ O ∨ G.head e ∈ O)
    (hout : ∀ v ∉ O, labels v = none)
    (hest : G.BoundaryFinEstimates O labels q μ)
    (herase : ∃ e : E, (G.onEdges (univ.erase e)).EdgeColorable q) :
    let J := G.privateLeafBoundary q O labels
    let lab := G.boundaryFinLabel (q := q) O labels
    let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
    let H := J.privatizeEnds (J.boundaryDetachSide lab D)
    H.BoundaryInitialReady (J.boundaryBalanceLabels lab D (Fin.last k)) q (boundaryFinTarget O labels) := by
  let K := G.withPrivateLeaves q O
  let lab := G.boundaryFinLabel (q := q) O labels
  let target := boundaryFinTarget O labels
  let J := G.privateLeafBoundary q O labels
  obtain ⟨e, c, hc⟩ := herase
  let C₀ : G.ColouringOn (univ.erase e) q := ⟨c, hc⟩
  obtain ⟨C, _⟩ := C₀.exists_extend_privateLeafSlots G O
  obtain ⟨marked, hm, hs⟩ := C.exists_initial_marks G O e hdeg
  let e' : G.PrivateLeafCopies q O := .inl e
  have heq : G.privateLeavesRetained q O (univ.erase e) = univ.erase e' :=
    G.privateLeavesRetained_delete O e
  let C' : K.ColouringOn (univ.erase e') q := heq ▸ C
  have same (v) : C'.coloursAt v = C.coloursAt v := ColouringOn.coloursAt_transport heq C v
  have sat (v) (hv : lab v = none) (x) (hx : x ∉ marked) : x ∈ C'.coloursAt v := by
    rw [same]
    have hv' := (G.boundaryFinLabel_none_iff O labels v).mp hv
    unfold oldLift at hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv'
    exact hs u (mem_filter.mp hu).1 x hx
  have parity (i x) (hx : x ∉ marked) :
      C'.coveredCount x (labelledBlock lab i) % 2 = target i % 2 := by
    unfold ColouringOn.coveredCount
    simp_rw [same]
    exact C.boundaryFin_initial_targets G O labels x (fun v hv => hs v hv x hx) i
  have prepared :
      let J' := K.boundaryGraph lab
      let D := J'.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
      let H := J'.privatizeEnds (J'.boundaryDetachSide lab D)
      let det := J'.boundaryBalanceLabels lab D (Fin.last k)
      H.BoundarySwitchHypotheses det (boundaryEdgeFraction : ℝ) q →
      H.BoundaryInitialReady det q target := by
    dsimp only
    convert K.boundary_ready_from_erased_copy lab
      ((K.boundaryGraph lab).boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q))
      (Fin.last k) hμ hD ((K.boundaryGraph lab).boundaryLargeCopies_hubs lab) e' C' marked target hm sat parity
      using 3
  dsimp only at prepared
  unfold boundaryGraph at prepared
  rw [G.boundaryFin_copies_eq O labels hcover hout] at prepared
  have one : 1 ≤ (boundaryEdgeFraction : ℝ) * q := by
    exact_mod_cast one_le_boundaryEdgeFraction_mul_budget hμ hD
  exact prepared (J.boundaryDetach_switch_hypotheses lab (Fin.last k) one (by omega)
    hest.full hest.low hest.mult hest.small)

#audit_mathlib_axioms privateLeafBoundary_initial_ready

end Stiebitz.Multigraph

namespace Stiebitz

open Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

set_option maxHeartbeats 1500000 in
/-- An ambient input gives the initial proper colouring with at most three
marks, together with the detached estimates and the detached exact degree rows. -/
theorem boundaryAmbient_initial_ready (R : Multigraph V E) (q μ : ℕ)
    (seed : Finset V) (copies : Finset E) {k : ℕ} (labels : V → Option (Fin k))
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hreg : R.Regular q) (hcap : R.maxMultiplicity ≤ μ)
    (hN : (R.order : ℚ) ≤ 5 * ((q : ℚ) / μ) + 19 / 4)
    (hS : ((q : ℚ) / μ) / 2 ≤ (seed.card : ℚ))
    (hdis : Disjoint copies (R.insideEdges seed))
    (herase : ∃ e : ↥copies, ((R.onEdges copies).onEdges (univ.erase e)).EdgeColorable q)
    (hlow : ∀ v ∈ seed, ((R.onEdges copies).degree v : ℚ) ≤ boundaryTolerance * q ∧ labels v = none)
    (hk : k ≤ 4)
    (hsmall : ((exceptionalVertices seedᶜ labels).card : ℚ) ≤ boundaryTolerance * ((q : ℚ) / μ))
    (hdense : (R.onEdges copies).BoundaryBlocksDense q labels) :
    let F := R.onEdges copies
    let O := seedᶜ
    let J := F.privateLeafBoundary q O labels
    let lab := F.boundaryFinLabel (q := q) O labels
    let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
    let H := J.privatizeEnds (J.boundaryDetachSide lab D)
    let det := J.boundaryBalanceLabels lab D (Fin.last k)
    let target := boundaryFinTarget O labels
    F.BoundaryFinEstimates O labels q μ ∧
      H.BoundarySwitchHypotheses det (boundaryEdgeFraction : ℝ) q ∧
      (∀ i, (∑ v ∈ labelledBlock det i, H.degree v) % 2 = (q * target i) % 2) ∧
      H.BoundaryInitialReady det q target := by
  let F := R.onEdges copies
  let O := seedᶜ
  let J := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  let D := J.boundaryLargeCopies lab (a := (boundaryEdgeFraction : ℝ)) (q := q)
  let H := J.privatizeEnds (J.boundaryDetachSide lab D)
  let det := J.boundaryBalanceLabels lab D (Fin.last k)
  let target := boundaryFinTarget O labels
  have hest := boundaryAmbient_fin_estimates R q μ seed copies labels hμ hD hreg hcap
    hN hS hdis hlow hsmall hdense
  have hdeg : F.maxDegree ≤ q :=
    (R.onEdges_maxDegree_le copies).trans ((R.maxDegree_le_iff q).mpr fun v => (hreg v).le)
  have hout : ∀ v ∉ O, labels v = none := fun v hv => (hlow v (by simpa [O] using hv)).2
  have one : 1 ≤ (boundaryEdgeFraction : ℝ) * q := by
    exact_mod_cast one_le_boundaryEdgeFraction_mul_budget hμ hD
  have hswitch : H.BoundarySwitchHypotheses det (boundaryEdgeFraction : ℝ) q :=
    J.boundaryDetach_switch_hypotheses lab (Fin.last k) one (by omega) hest.full hest.low hest.mult hest.small
  refine ⟨hest, hswitch, ?_, F.privateLeafBoundary_initial_ready O labels hk hμ hD hdeg
    (R.onEdges_meets_compl_of_disjoint_insideEdges seed copies hdis) hout hest herase⟩
  intro i
  have heq : (∑ v ∈ labelledBlock det i, H.degree v) = ∑ v ∈ labelledBlock lab i, J.degree v := by
    convert J.boundaryDetach_sum_degree lab D (Fin.last k) (J.boundaryLargeCopies_hubs lab) i using 3
  change (∑ v ∈ labelledBlock det i, H.degree v) % 2 = (q * target i) % 2
  rw [heq]
  exact hest.rows i

#audit_mathlib_axioms boundaryAmbient_initial_ready

end Stiebitz
