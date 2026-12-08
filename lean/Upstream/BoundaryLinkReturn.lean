import StiebitzOverfull.BoundaryPrivatize
import StiebitzOverfull.BoundaryContracts
import StiebitzOverfull.BoundaryRecolouringBounds
import StiebitzOverfull.AxiomAudit
import Upstream.CFSMultigraphBridge
import Overfull.V64BoundaryCompletionLinkReturn
import Overfull.V64BoundaryCompletionBalanceLinks

/-! Restore all large connections of Appendix B. The two vertex models for
the private endpoint construction are identified before the Hall argument. -/

open Finset
open scoped Classical

namespace Stiebitz.Multigraph

variable {V E : Type} (G : Multigraph V E) {k q : ℕ}

/-- Side detached in the manuscript: keep the endpoint with no label. -/
noncomputable def boundaryDetachSide (labels : V → Option (Fin k)) (copies : Finset E) (e : E) :
    Option Bool := by
  classical
  exact if e ∈ copies then
    if labels (G.tail e) = none then some true else some false
  else none

/-- A detached copy joins one unlabelled vertex to a labelled vertex. -/
def BoundaryLink (labels : V → Option (Fin k)) (u : V) (i : Fin k) (e : E) : Prop :=
  ∃ v, labels v = some i ∧ G.HasEndpoints u v e

@[simp] theorem toCFS_boundaryLink (labels : V → Option (Fin k)) (u : V) (i : Fin k) (e : E) :
    G.toCFS.InLink labels u i e ↔ G.BoundaryLink labels u i e := by
  simp [Overfull.V64.Multigraph.InLink, Overfull.V64.Multigraph.Joins, BoundaryLink,
    HasEndpoints, toCFS]

variable (labels : V → Option (Fin k)) (copies : Finset E)

private theorem boundaryDetach_by_cases
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (e : E) : (e ∉ copies ∧ G.boundaryDetachSide labels copies e = none) ∨
      (e ∈ copies ∧ labels (G.tail e) = none ∧
        (∃ i, labels (G.head e) = some i) ∧ G.boundaryDetachSide labels copies e = some true) ∨
      (e ∈ copies ∧ labels (G.head e) = none ∧
        (∃ i, labels (G.tail e) = some i) ∧ G.boundaryDetachSide labels copies e = some false) := by
  classical
  by_cases he : e ∈ copies
  · obtain ⟨u, i, hu, v, hv, h⟩ := hubs e he
    rcases h with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · right; left
      have hp : labels (G.tail e) = none := ht ▸ hu
      exact ⟨he, hp, ⟨i, hh ▸ hv⟩, by simp [boundaryDetachSide, he, hp]⟩
    · right; right
      have hp : labels (G.tail e) = some i := hh ▸ hv
      exact ⟨he, ht ▸ hu, ⟨i, hp⟩, by simp [boundaryDetachSide, he, hp]⟩
  · exact Or.inl ⟨he, by simp [boundaryDetachSide, he]⟩

/-- At an old vertex, precisely the detached incidences at labelled vertices
have been removed. -/
theorem boundaryDetach_inl_incides_iff
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (v : V) (e : E) :
    (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides (.inl v) e ↔
      G.Incides v e ∧ (labels v = none ∨ e ∉ copies) := by
  rcases G.boundaryDetach_by_cases labels copies hubs e with
    ⟨he, hs⟩ | ⟨he, hu, ⟨i, hv⟩, hs⟩ | ⟨he, hu, ⟨i, hv⟩, hs⟩
  · simp [Incides, privatizeEnds, hs, he]
  · simp [Incides, privatizeEnds, hs, he]
    constructor
    · intro h
      exact ⟨Or.inl h, h ▸ hu⟩
    · rintro ⟨h | h, hnone⟩
      · exact h
      · rw [← h, hv] at hnone
        cases hnone
  · simp [Incides, privatizeEnds, hs, he]
    constructor
    · intro h
      exact ⟨Or.inr h, h ▸ hu⟩
    · rintro ⟨h | h, hnone⟩
      · rw [← h, hv] at hnone
        cases hnone
      · exact h

/-- Properness in the graph with actual private vertices implies precisely
the condition used by the checked restoration theorem. -/
theorem boundaryDetach_proper_toCFS
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    {c : E → Fin q} (hc : (G.privatizeEnds (G.boundaryDetachSide labels copies)).ProperColoring c) :
    G.toCFS.ProperDetached labels copies c := by
  intro v e f he hf hfree hsame
  by_contra hne
  exact hc hne
    ⟨.inl v,
      (G.boundaryDetach_inl_incides_iff labels copies hubs v e).mpr
        ⟨(G.toCFS_incident v e).mp he, hfree.imp_right And.left⟩,
      (G.boundaryDetach_inl_incides_iff labels copies hubs v f).mpr
        ⟨(G.toCFS_incident v f).mp hf, hfree.imp_right And.right⟩⟩ hsame

/-- The new private vertex for a particular copy has its original recipient
label and is covered by that copy only. -/
private theorem boundaryDetach_private_iff
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (c : E → Fin q) (i : Fin k) (x : Fin q) (e : E) :
    (G.privatizedLabels (G.boundaryDetachSide labels copies) labels (.inr e) = some i ∧
      ∃ f, (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides (.inr e) f ∧ c f = x) ↔
      e ∈ copies ∧ c e = x ∧ ∃ v, G.Incides v e ∧ labels v = some i := by
  have heq (f : E) (h : (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides (.inr e) f) :
      f = e := by
    cases hs : G.boundaryDetachSide labels copies f with
    | none => simp [Incides, privatizeEnds, hs] at h
    | some b => cases b <;> simpa [Incides, privatizeEnds, hs] using h
  have hc :
      (∃ f, (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides (.inr e) f ∧ c f = x) ↔
      (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides (.inr e) e ∧ c e = x := by
    constructor
    · rintro ⟨f, hf, h⟩
      obtain rfl := heq f hf
      exact ⟨hf, h⟩
    · rintro ⟨hf, h⟩
      exact ⟨e, hf, h⟩
  rw [hc]
  rcases G.boundaryDetach_by_cases labels copies hubs e with
    ⟨he, hs⟩ | ⟨he, hu, ⟨j, hv⟩, hs⟩ | ⟨he, hu, ⟨j, hv⟩, hs⟩
  · simp [privatizedLabels, he, hs]
  · simpa [privatizedLabels, hs, Incides, privatizeEnds, hv, he, hu] using
      (and_comm : j = i ∧ c e = x ↔ c e = x ∧ j = i)
  · simpa [privatizedLabels, hs, Incides, privatizeEnds, hv, he, hu] using
      (and_comm : j = i ∧ c e = x ↔ c e = x ∧ j = i)

variable [Fintype V] [Fintype E]

/-- Exact transfer of label coverage between tagged vertices and the upstream
count of old recipients plus private ends. No parity information is lost. -/
theorem boundaryDetach_cover_toCFS
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (c : E → Fin q) (i : Fin k) (x : Fin q) :
    ((univ : Finset (V ⊕ E)).filter (fun w =>
      G.privatizedLabels (G.boundaryDetachSide labels copies) labels w = some i ∧
      ∃ f, (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides w f ∧ c f = x)).card =
      G.toCFS.detachedCover labels copies c x i := by
  classical
  unfold Overfull.V64.Multigraph.detachedCover
  have old (v : V) :
      (G.privatizedLabels (G.boundaryDetachSide labels copies) labels (.inl v) = some i ∧
        ∃ f, (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides (.inl v) f ∧ c f = x) ↔
        v ∈ G.toCFS.coveredRecipients labels copies c x i := by
    simp only [privatizedLabels, Overfull.V64.Multigraph.mem_coveredRecipients, G.toCFS_incident,
      G.boundaryDetach_inl_incides_iff labels copies hubs]
    constructor
    · rintro ⟨hv, f, ⟨hf, hn | hn⟩, hc⟩
      · simp [hn] at hv
      · exact ⟨hv, f, hf, hn, hc⟩
    · rintro ⟨hv, f, hf, hn, hc⟩
      exact ⟨hv, f, ⟨hf, Or.inr hn⟩, hc⟩
  have fresh (e : E) :
      (G.privatizedLabels (G.boundaryDetachSide labels copies) labels (.inr e) = some i ∧
        ∃ f, (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides (.inr e) f ∧ c f = x) ↔
        e ∈ G.toCFS.detachedEnds labels copies c x i := by
    rw [G.boundaryDetach_private_iff labels copies hubs, Overfull.V64.Multigraph.mem_detachedEnds]
    simp only [G.toCFS_incident]
  rw [Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  · rw [← Finset.card_filter]
    congr 1
    ext v
    simpa using old v
  · rw [← Finset.card_filter]
    congr 1
    ext e
    simpa using fresh e


/-- Return every detached incidence to its original recipient. This preserves
each label count and colour-class size, and preserves the colours at each
unlabelled vertex. This is the final Hall restoration in both boundary lemmas. -/
theorem restore_boundary_connections [DecidableEq V] (qpos : 0 < q) {μ : ℕ} {a : ℝ}
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (large : ∀ u i, labels u = none → ∀ e ∈ copies, G.BoundaryLink labels u i e →
      8 * a * q ≤ ((copies.filter (G.BoundaryLink labels u i)).card : ℝ))
    (lowDegree : ∀ v, labels v ≠ none → (G.degree v : ℝ) ≤ a * q)
    (mult : G.maxMultiplicity ≤ μ)
    (fewEdges : (μ : ℝ) * Fintype.card E ≤ a * (q : ℝ) ^ 2)
    (ratio : 5 * (μ : ℝ) < a * q)
    (c : E → Fin q) (proper : (G.privatizeEnds (G.boundaryDetachSide labels copies)).ProperColoring c)
    (sizes : ∀ x, ((univ.filter fun e => c e = x).card : ℝ) ≤ (Fintype.card E : ℝ) / q + 5) :
    ∃ c' : E → Fin q, G.ProperColoring c' ∧
      (∀ x, (univ.filter fun e => c' e = x).card = (univ.filter fun e => c e = x).card) ∧
      (∀ v, labels v = none → ∀ x,
        (∃ e, (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides (.inl v) e ∧ c e = x) →
          ∃ e, G.Incides v e ∧ c' e = x) ∧
      ∀ x i, ((labelledBlock labels i).filter (fun v => ∃ e, G.Incides v e ∧ c' e = x)).card =
        ((univ : Finset (V ⊕ E)).filter (fun w =>
          G.privatizedLabels (G.boundaryDetachSide labels copies) labels w = some i ∧
          ∃ f, (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides w f ∧ c f = x)).card := by
  obtain ⟨c', hc', hcount, hvertices, hlabels⟩ :=
    G.toCFS.restore_large_links labels qpos copies (by simpa only [G.toCFS_boundaryLink] using hubs)
      (by simpa only [G.toCFS_boundaryLink] using large) (by simpa only [G.toCFS_degree] using lowDegree)
      (fun u v => (G.toCFS_multiplicity u v).trans_le ((G.multiplicity_le_maxMultiplicity u v).trans mult))
      fewEdges ratio c (G.boundaryDetach_proper_toCFS labels copies hubs proper) sizes
  refine ⟨c', G.proper_of_toCFS hc', hcount, ?_, ?_⟩
  · intro v hv x h
    have h' : ∃ e, G.toCFS.Incident v e ∧ c e = x := by
      obtain ⟨e, he, hcol⟩ := h
      exact ⟨e, (G.toCFS_incident v e).mpr ((G.boundaryDetach_inl_incides_iff labels copies hubs v e).mp he).1,
        hcol⟩
    simpa only [G.toCFS_incident] using hvertices v hv x h'
  · intro x i
    have hc := G.boundaryDetach_cover_toCFS labels copies hubs c i x
    have hl := (hlabels x i).trans hc.symm
    convert hl using 1 <;> congr 1 <;> ext w <;> simp [labelledBlock, and_comm]


/-- Place unused private vertices in an arbitrary label. They are isolated,
so this bookkeeping does not change any coverage count. -/
noncomputable def boundaryBalanceLabels (anchor : Fin k) : V ⊕ E → Option (Fin k)
  | .inl v => labels v
  | .inr e => if e ∈ copies then
      G.privatizedLabels (G.boundaryDetachSide labels copies) labels (.inr e)
    else some anchor

omit [Fintype V] [Fintype E] in
theorem boundaryBalanceLabels_none_iff (anchor : Fin k)
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (w : V ⊕ E) : G.boundaryBalanceLabels labels copies anchor w = none ↔
      ∃ v, w = .inl v ∧ labels v = none := by
  cases w with
  | inl v => simp [boundaryBalanceLabels]
  | inr e =>
    rcases G.boundaryDetach_by_cases labels copies hubs e with
      ⟨he, _⟩ | ⟨he, _, ⟨i, hv⟩, hs⟩ | ⟨he, _, ⟨i, hv⟩, hs⟩
    · simp [boundaryBalanceLabels, he]
    · simp [boundaryBalanceLabels, privatizedLabels, he, hs, hv]
    · simp [boundaryBalanceLabels, privatizedLabels, he, hs, hv]

theorem boundaryBalance_cover_toCFS (anchor : Fin k)
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (c : E → Fin q) (i : Fin k) (x : Fin q) :
    ((G.privatizeEnds (G.boundaryDetachSide labels copies)).toCFS).coverCount c x
      (fun w => G.boundaryBalanceLabels labels copies anchor w = some i) =
        G.toCFS.detachedCover labels copies c x i := by
  rw [← G.boundaryDetach_cover_toCFS labels copies hubs c i x]
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Multigraph.toCFS_incident]
  cases w with
  | inl v => rfl
  | inr e =>
    by_cases he : e ∈ copies
    · simp [boundaryBalanceLabels, he]
    · have hnone : ¬ ∃ f, (G.privatizeEnds (G.boundaryDetachSide labels copies)).Incides (.inr e) f ∧
          c f = x := by
        rintro ⟨f, hf, _⟩
        rcases hf with hf | hf
        · change (if G.boundaryDetachSide labels copies f = some false then Sum.inr f
              else Sum.inl (G.tail f)) = Sum.inr e at hf
          split at hf
          · obtain rfl := Sum.inr.inj hf
            simp [boundaryDetachSide, he] at *
          · cases hf
        · change (if G.boundaryDetachSide labels copies f = some true then Sum.inr f
              else Sum.inl (G.head f)) = Sum.inr e at hf
          split at hf
          · obtain rfl := Sum.inr.inj hf
            simp [boundaryDetachSide, he] at *
          · cases hf
      simp [hnone]

/-- After the label parities have been corrected on the detached graph, the
last two steps in Appendix B are unconditional: balance the classes and then
restore all large connections with Hall's theorem. -/
theorem balance_and_restore_boundary_connections [DecidableEq V]
    (anchor : Fin k) (hk : k ≤ 5) (qpos : 0 < q) {μ : ℕ}
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (large : ∀ u i, labels u = none → ∀ e ∈ copies, G.BoundaryLink labels u i e →
      8 * (boundaryEdgeFraction : ℝ) * q ≤ ((copies.filter (G.BoundaryLink labels u i)).card : ℝ))
    (lowDegree : ∀ v, labels v ≠ none → (G.degree v : ℝ) ≤ (boundaryEdgeFraction : ℝ) * q)
    (mult : G.maxMultiplicity ≤ μ)
    (fewEdges : (μ : ℝ) * Fintype.card E ≤ (boundaryEdgeFraction : ℝ) * (q : ℝ) ^ 2)
    (c : E → Fin q) (proper : (G.privatizeEnds (G.boundaryDetachSide labels copies)).ProperColoring c)
    (covers : ∀ v, labels v = none → ∀ x, ∃ e, G.Incides v e ∧ c e = x)
    (target : Fin k → ℕ)
    (hpar : ∀ i x, G.toCFS.detachedCover labels copies c x i % 2 = target i % 2) :
    ∃ c' : E → Fin q, G.ProperColoring c' ∧
      (∀ v, labels v = none → ∀ x, ∃ e, G.Incides v e ∧ c' e = x) ∧
      (∀ x i, ((labelledBlock labels i).filter (fun v => ∃ e, G.Incides v e ∧ c' e = x)).card % 2 =
        target i % 2) ∧
      ∀ x, ((univ.filter fun e => c' e = x).card : ℝ) ≤ (Fintype.card E : ℝ) / q + 5 := by
  have ratio : 5 * (μ : ℝ) < (boundaryEdgeFraction : ℝ) * q := by
    exact_mod_cast boundary_restore_ratio hμ hD
  let J := G.privatizeEnds (G.boundaryDetachSide labels copies)
  let lab := G.boundaryBalanceLabels labels copies anchor
  have hp : J.toCFS.Proper c := by
    intro w e f he hf hsame
    by_contra hne
    exact proper hne ⟨w, (J.toCFS_incident w e).mp he, (J.toCFS_incident w f).mp hf⟩ hsame
  have cov : ∀ w, lab w = none → ∀ x, ∃ e, J.toCFS.Incident w e ∧ c e = x := by
    intro w hw x
    obtain ⟨v, rfl, hv⟩ := (G.boundaryBalanceLabels_none_iff labels copies anchor hubs w).mp hw
    obtain ⟨e, he, hc⟩ := covers v hv x
    exact ⟨e, (J.toCFS_incident (.inl v) e).mpr
      ((G.boundaryDetach_inl_incides_iff labels copies hubs v e).mpr ⟨he, Or.inl hv⟩), hc⟩
  have hcount (d : E → Fin q) (i : Fin k) (x : Fin q) :
      J.toCFS.coverCount d x (fun w => lab w = some i) = G.toCFS.detachedCover labels copies d x i :=
    G.boundaryBalance_cover_toCFS labels copies anchor hubs d i x
  obtain ⟨d, hd, hdcov, hdpar, _, hdsizes⟩ := Overfull.V64.Multigraph.balance_before_restoration hk qpos
      J.toCFS lab c hp cov (by
        intro i x y
        rw [hcount, hcount, hpar, hpar])
  obtain ⟨c', hc', hccount, hccov, hcpar⟩ :=
    G.restore_boundary_connections labels copies qpos hubs large lowDegree mult fewEdges ratio d
      (J.proper_of_toCFS hd) hdsizes
  refine ⟨c', hc', ?_, ?_, ?_⟩
  · intro v hv x
    apply hccov v hv x
    simpa only [Multigraph.toCFS_incident] using hdcov (.inl v) hv x
  · intro x i
    have horig := hcpar x i
    have hpriv := G.boundaryDetach_cover_toCFS labels copies hubs d i x
    have heq : ((labelledBlock labels i).filter (fun v => ∃ e, G.Incides v e ∧ c' e = x)).card =
        G.toCFS.detachedCover labels copies d x i := horig.trans (by
      convert hpriv using 1
      congr 1
      ext w
      simp)
    rw [heq, ← hcount, hdpar, hcount, hpar]
  · intro x
    rw [hccount]
    exact hdsizes x

#audit_mathlib_axioms restore_boundary_connections
#audit_mathlib_axioms balance_and_restore_boundary_connections

end Stiebitz.Multigraph
