import Upstream.BoundaryLinkReturn
import Overfull.V64SwitchParitySwitch
import Overfull.V64BoundaryCompletionParityTree

/-! The adjacent-label Kempe switch and its composition over every component
of the switching graph, in the local edge-copy model of Appendix B. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Multigraph V E) {k : ℕ} (labels : V → Option (Fin k))

/-- Copies from a vertex to one labelled part. -/
noncomputable def boundaryLinkCopies (u : V) (i : Fin k) : Finset E :=
  univ.filter (G.BoundaryLink labels u i)

omit [Fintype V] [DecidableEq V] in
theorem mem_boundaryLinkCopies {u : V} {i : Fin k} {e : E} :
    e ∈ G.boundaryLinkCopies labels u i ↔ G.BoundaryLink labels u i e := by
  simp [boundaryLinkCopies]

noncomputable def boundaryLinkWeight (q : ℕ) (u : V) (i : Fin k) : ℝ :=
  ((G.boundaryLinkCopies labels u i).card : ℝ) / q

def BoundaryLargeLink (a : ℝ) (q : ℕ) (u : V) (i : Fin k) : Prop :=
  8 * a * q ≤ ((G.boundaryLinkCopies labels u i).card : ℝ)

/-- Copies incident to the given vertex that do not belong to a large link. -/
noncomputable def boundaryOutsideLargeLinks (a : ℝ) (q : ℕ) (u : V) : Finset E :=
  (G.incidentEdges u).filter fun e =>
    ¬ ∃ i, e ∈ G.boundaryLinkCopies labels u i ∧ G.BoundaryLargeLink labels a q u i

/-- The adjacent-label switch condition of Appendix B. -/
noncomputable def boundarySwitchGraph (a : ℝ) (q : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ 4 * (k : ℝ)^2 <
    ∑ u ∈ univ.filter (fun u => labels u = none),
      max (G.boundaryLinkWeight labels q u i * G.boundaryLinkWeight labels q u j - 100 * a) 0
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [DecidableEq V] in
@[simp] theorem boundarySwitchGraph_adj {a : ℝ} {q : ℕ} {i j : Fin k} :
    (G.boundarySwitchGraph labels a q).Adj i j ↔ i ≠ j ∧ 4 * (k : ℝ)^2 <
      ∑ u ∈ univ.filter (fun u => labels u = none),
        max (G.boundaryLinkWeight labels q u i * G.boundaryLinkWeight labels q u j - 100 * a) 0 := Iff.rfl

/-- The cover count refers to actual vertices before label contraction. -/
noncomputable def boundaryCoverCount {C : Type} (colour : E → C) (x : C) (i : Fin k) : ℕ :=
  (univ.filter fun v => labels v = some i ∧ ∃ e, G.Incides v e ∧ colour e = x).card

structure BoundarySwitchHypotheses (a : ℝ) (q : ℕ) : Prop where
  enoughColours : 1 ≤ a * q
  saturated : ∀ u, labels u = none → G.degree u = q
  labelledDegree : ∀ v, labels v ≠ none → (G.degree v : ℝ) ≤ a * q
  privateEnds : ∀ u i v e, labels u = none → labels v = some i →
    G.HasEndpoints u v e → G.BoundaryLargeLink labels a q u i → G.degree v = 1
  fewOutside : ∀ u, labels u = none →
    ((G.boundaryOutsideLargeLinks labels a q u).card : ℝ) ≤ 41 * a * q

omit [Fintype V] [DecidableEq V] in
@[simp] theorem toCFS_link_eq (u : V) (i : Fin k) :
    G.toCFS.link labels u i = G.boundaryLinkCopies labels u i := by
  ext e
  simp only [Overfull.V64.Multigraph.mem_link_iff_joins, G.mem_boundaryLinkCopies, BoundaryLink,
    Overfull.V64.Multigraph.Joins, HasEndpoints, toCFS, Prod.mk.injEq]

omit [Fintype V] in
private theorem toCFS_outsideLarge_eq (a : ℝ) (q : ℕ) (u : V) :
    G.toCFS.outsideLarge labels a q u = G.boundaryOutsideLargeLinks labels a q u := by
  ext e
  rw [Overfull.V64.Multigraph.mem_outsideLarge]
  simp only [G.toCFS_incident, boundaryOutsideLargeLinks, mem_filter, G.mem_incidentEdges]
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨he, fun ⟨i, hi, hlarge⟩ => hn ⟨i, ?_, ?_⟩⟩
    · exact ((G.toCFS.mem_link labels).mp ((G.toCFS_link_eq labels u i).symm ▸ hi)).2
    · simpa only [Overfull.V64.Multigraph.LargeLink, G.toCFS_link_eq labels, BoundaryLargeLink] using hlarge
  · rintro ⟨he, hn⟩
    refine ⟨he, fun ⟨i, hi, hlarge⟩ => hn ⟨i, ?_, ?_⟩⟩
    · exact (G.toCFS_link_eq labels u i) ▸ ((G.toCFS.mem_link labels).mpr ⟨(G.toCFS_incident u e).mpr he, hi⟩)
    · simpa only [Overfull.V64.Multigraph.LargeLink, G.toCFS_link_eq labels, BoundaryLargeLink] using hlarge

omit [DecidableEq V] in
theorem toCFS_switchGraph_eq (a : ℝ) (q : ℕ) :
    G.toCFS.switchGraph labels a q = G.boundarySwitchGraph labels a q := by
  ext i j
  simp only [Overfull.V64.Multigraph.switchGraph_adj, G.boundarySwitchGraph_adj,
    Overfull.V64.Multigraph.switchSurplus, Overfull.V64.Multigraph.linkWeight, G.toCFS_link_eq labels,
    boundaryLinkWeight]

theorem toCFS_coverCount_eq {C : Type} (colour : E → C) (x : C) (i : Fin k) :
    G.toCFS.coverCount colour x (fun w => labels w = some i) = G.boundaryCoverCount labels colour x i := by
  unfold Overfull.V64.Multigraph.coverCount boundaryCoverCount
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, G.toCFS_incident]

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem toCFS_proper {q : ℕ} {f : E → Fin q} (hf : G.ProperColoring f) :
    G.toCFS.Proper f := by
  intro v e f' he hf' hcol
  by_contra hn
  exact hf hn ⟨v, (G.toCFS_incident v e).mp he, (G.toCFS_incident v f').mp hf'⟩ hcol

omit [Fintype V] in
private theorem toCFS_privateEnds {a : ℝ} {q : ℕ}
    (h : G.BoundarySwitchHypotheses labels a q) : G.toCFS.PrivateEnds labels a q := by
  intro u i hu hlarge e he
  rw [G.toCFS_degree]
  have hv := ((G.toCFS.mem_link labels).mp he).2
  have hj := G.toCFS.joins_otherEnd ((G.toCFS.mem_link labels).mp he).1
  have hj' : G.HasEndpoints u (G.toCFS.otherEnd u e) e := by
    simpa only [Overfull.V64.Multigraph.Joins, HasEndpoints, toCFS, Prod.mk.injEq] using hj
  apply h.privateEnds u i _ e hu hv hj'
  simpa only [Overfull.V64.Multigraph.LargeLink, G.toCFS_link_eq labels, BoundaryLargeLink] using hlarge

private theorem toCFS_parityCorrection {a : ℝ} {q : ℕ} (h : G.BoundarySwitchHypotheses labels a q) :
    G.toCFS.ParityCorrection labels q (G.boundarySwitchGraph labels a q) := by
  rw [← G.toCFS_switchGraph_eq]
  apply G.toCFS.parityCorrection labels h.enoughColours
  · intro u hu
    rw [G.toCFS_degree]
    exact h.saturated u hu
  · intro v hv
    rw [G.toCFS_degree]
    exact h.labelledDegree v hv
  · exact G.toCFS_privateEnds labels h
  · intro v hv
    rw [G.toCFS_outsideLarge_eq labels]
    exact h.fewOutside v hv

/-- The switch reverses the four specified coverage parities and keeps all
other label-colour parities. Each edge copy keeps its own identity. -/
theorem boundary_adjacent_parity_switch {a : ℝ} {q : ℕ}
    (h : G.BoundarySwitchHypotheses labels a q) {i j : Fin k}
    (hij : (G.boundarySwitchGraph labels a q).Adj i j)
    {f : E → Fin q} (hf : G.ProperColoring f) {c d : Fin q} (hcd : c ≠ d) :
    ∃ f' : E → Fin q, G.ProperColoring f' ∧ ∀ l x,
      G.boundaryCoverCount labels f' x l % 2 =
        (G.boundaryCoverCount labels f x l + if (l = i ∨ l = j) ∧ (x = c ∨ x = d) then 1 else 0) % 2 := by
  obtain ⟨f', hf', hp⟩ :=
    Overfull.V64.Multigraph.ParityCorrection.label_first G.toCFS labels
      (G.toCFS_parityCorrection labels h) i j hij f (G.toCFS_proper hf) c d hcd
  exact ⟨f', G.proper_of_toCFS hf', fun l x => by simpa only [G.toCFS_coverCount_eq labels] using hp x l⟩

/-- Restore all individual labels once their merged components have the
correct parity. The input degree congruences are independent of the colouring. -/
theorem boundary_restore_original_parities {a : ℝ} {q : ℕ}
    (h : G.BoundarySwitchHypotheses labels a q) (target : Fin k → ℕ)
    (row : ∀ i, (∑ v ∈ univ.filter (fun v => labels v = some i), G.degree v) % 2 = (q * target i) % 2)
    {f : E → Fin q} (hf : G.ProperColoring f)
    (components : ∀ j x,
      (∑ i ∈ univ.filter (fun i => (G.boundarySwitchGraph labels a q).Reachable j i),
        G.boundaryCoverCount labels f x i) % 2 =
      (∑ i ∈ univ.filter (fun i => (G.boundarySwitchGraph labels a q).Reachable j i), target i) % 2) :
    ∃ f' : E → Fin q, G.ProperColoring f' ∧ ∀ i x, G.boundaryCoverCount labels f' x i % 2 = target i % 2 := by
  obtain ⟨f', hf', hp⟩ := Overfull.V64.Multigraph.correct_original_parities G.toCFS labels
    (G.boundarySwitchGraph labels a q)
    (Overfull.V64.Multigraph.ParityCorrection.label_first G.toCFS labels (G.toCFS_parityCorrection labels h))
    target (fun i => by simpa only [G.toCFS_degree] using row i) f (G.toCFS_proper hf)
    (fun j x => by
      simp only [G.toCFS_coverCount_eq labels]
      convert components j x using 4)
  exact ⟨f', G.proper_of_toCFS hf', fun i x => by simpa only [G.toCFS_coverCount_eq labels] using hp i x⟩

#audit_mathlib_axioms Stiebitz.Multigraph.boundary_adjacent_parity_switch
#audit_mathlib_axioms Stiebitz.Multigraph.boundary_restore_original_parities

section Detachment

variable {a : ℝ} {q : ℕ}

/-- Detach exactly the copies of the large links at unlabelled vertices. -/
noncomputable def boundaryLargeCopies : Finset E :=
  univ.filter fun e => ∃ u i, labels u = none ∧
    G.BoundaryLink labels u i e ∧ G.BoundaryLargeLink labels a q u i

omit [DecidableEq V] in
theorem mem_boundaryLargeCopies {e : E} :
    e ∈ G.boundaryLargeCopies labels (a := a) (q := q) ↔
      ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e ∧ G.BoundaryLargeLink labels a q u i := by
  simp [boundaryLargeCopies]

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem link_expanded (u : V) (i : Fin k) (e : E) :
    G.BoundaryLink labels u i e ↔
      (G.tail e = u ∧ labels (G.head e) = some i) ∨
        (G.head e = u ∧ labels (G.tail e) = some i) := by
  constructor
  · rintro ⟨v, hv, hp | hp⟩
    · exact Or.inl ⟨hp.1, hp.2 ▸ hv⟩
    · exact Or.inr ⟨hp.2, hp.1 ▸ hv⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨_, hv, Or.inl ⟨hu, rfl⟩⟩
    · exact ⟨_, hv, Or.inr ⟨rfl, hu⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem boundaryLink_unique {u v : V} {i j : Fin k} {e : E}
    (hv : labels v = none)
    (hl : G.BoundaryLink labels u i e) (hr : G.BoundaryLink labels v j e) : u = v ∧ i = j := by
  rcases (G.link_expanded labels u i e).mp hl with ⟨hu', hi⟩ | ⟨hu', hi⟩
  all_goals rcases (G.link_expanded labels v j e).mp hr with ⟨hv', hj⟩ | ⟨hv', hj⟩
  · exact ⟨hu'.symm.trans hv', Option.some.inj (hi.symm.trans hj)⟩
  · rw [hv', hv] at hi
    cases hi
  · rw [hv', hv] at hi
    cases hi
  · exact ⟨hu'.symm.trans hv', Option.some.inj (hi.symm.trans hj)⟩

omit [DecidableEq V] in
theorem boundaryLargeCopies_hubs :
    ∀ e ∈ G.boundaryLargeCopies labels (a := a) (q := q),
      ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e := by
  intro e he
  obtain ⟨u, i, hu, hi, _⟩ := (G.mem_boundaryLargeCopies labels).mp he
  exact ⟨u, i, hu, hi⟩

omit [DecidableEq V] in
/-- A connection that is detached has all its copies detached. -/
theorem boundaryLargeCopies_large {u : V} {i : Fin k} {e : E} (hu : labels u = none)
    (he : e ∈ G.boundaryLargeCopies labels (a := a) (q := q))
    (hl : G.BoundaryLink labels u i e) :
    8 * a * q ≤ (((G.boundaryLargeCopies labels (a := a) (q := q)).filter
      (G.BoundaryLink labels u i)).card : ℝ) := by
  obtain ⟨v, j, hv, hr, hlarge⟩ := (G.mem_boundaryLargeCopies labels).mp he
  obtain ⟨rfl, rfl⟩ := G.boundaryLink_unique labels hv hl hr
  have same :
      (G.boundaryLargeCopies labels (a := a) (q := q)).filter (G.BoundaryLink labels u i) =
        G.boundaryLinkCopies labels u i := by
    ext f
    simp only [mem_filter, G.mem_boundaryLinkCopies, G.mem_boundaryLargeCopies]
    exact ⟨And.right, fun hf => ⟨⟨u, i, hu, hf, hlarge⟩, hf⟩⟩
  rw [same]
  exact hlarge

variable (copies : Finset E) (anchor : Fin k)

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem boundaryDetach_endpoint_labels
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (e : E) :
    let J := G.privatizeEnds (G.boundaryDetachSide labels copies)
    let lab := G.boundaryBalanceLabels labels copies anchor
    lab (J.tail e) = labels (G.tail e) ∧ lab (J.head e) = labels (G.head e) := by
  by_cases he : e ∈ copies
  · obtain ⟨u, i, hu, hlink⟩ := hubs e he
    rcases (G.link_expanded labels u i e).mp hlink with ⟨hp, hi⟩ | ⟨hp, hi⟩
    · have htail : labels (G.tail e) = none := hp ▸ hu
      simp [privatizeEnds, boundaryDetachSide, he, htail, boundaryBalanceLabels, privatizedLabels]
    · simp [privatizeEnds, boundaryDetachSide, he, hi, boundaryBalanceLabels, privatizedLabels]
  · simp [privatizeEnds, boundaryDetachSide, he, boundaryBalanceLabels]

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem boundaryDetach_endpoints_at_hub
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    {u : V} (hu : labels u = none) (e : E) :
    let J := G.privatizeEnds (G.boundaryDetachSide labels copies)
    (J.tail e = .inl u ↔ G.tail e = u) ∧ (J.head e = .inl u ↔ G.head e = u) := by
  by_cases he : e ∈ copies
  · obtain ⟨v, i, hv, hlink⟩ := hubs e he
    rcases (G.link_expanded labels v i e).mp hlink with ⟨hp, hi⟩ | ⟨hp, hi⟩
    · have htail : labels (G.tail e) = none := hp ▸ hv
      have hhead : G.head e ≠ u := fun h => by rw [h, hu] at hi; cases hi
      simp [privatizeEnds, boundaryDetachSide, he, htail, hhead]
    · have htail : G.tail e ≠ u := fun h => by rw [h, hu] at hi; cases hi
      simp [privatizeEnds, boundaryDetachSide, he, hi, htail]
  · simp [privatizeEnds, boundaryDetachSide, he]

omit [Fintype V] [DecidableEq V] in
/-- Detachment leaves every labelled link at an exceptional vertex identical
as a set of physical edge copies. -/
theorem boundaryDetach_linkCopies
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    {u : V} (hu : labels u = none) (i : Fin k) :
    (G.privatizeEnds (G.boundaryDetachSide labels copies)).boundaryLinkCopies
      (G.boundaryBalanceLabels labels copies anchor) (.inl u) i = G.boundaryLinkCopies labels u i := by
  ext e
  rw [mem_boundaryLinkCopies, mem_boundaryLinkCopies, link_expanded, link_expanded]
  have ⟨ht, hh⟩ := G.boundaryDetach_endpoints_at_hub labels copies hubs hu e
  have ⟨htl, hhl⟩ := G.boundaryDetach_endpoint_labels labels copies anchor hubs e
  rw [ht, hh, htl, hhl]

omit [DecidableEq V] in
/-- The exceptional vertices and the switching graph are unchanged by the
detachment, including when isolated dummy vertices are present. -/
theorem boundaryDetach_switchGraph
    (hubs : ∀ e ∈ copies, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e) :
    (G.privatizeEnds (G.boundaryDetachSide labels copies)).boundarySwitchGraph
      (G.boundaryBalanceLabels labels copies anchor) a q = G.boundarySwitchGraph labels a q := by
  let J := G.privatizeEnds (G.boundaryDetachSide labels copies)
  let lab := G.boundaryBalanceLabels labels copies anchor
  let inl : V ↪ V ⊕ E := ⟨Sum.inl, Sum.inl_injective⟩
  have hs : (univ.filter fun w => lab w = none) =
      (univ.filter fun v => labels v = none).map inl := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_map]
    cases w with
    | inl v => simp [lab, boundaryBalanceLabels, inl]
    | inr e =>
      simp [lab, G.boundaryBalanceLabels_none_iff labels copies anchor hubs, inl]
  ext i j
  simp only [boundarySwitchGraph_adj, show G.boundaryBalanceLabels labels copies anchor = lab from rfl,
    hs, sum_map]
  have heq :
      (∑ u ∈ univ.filter (fun u => labels u = none),
        max (J.boundaryLinkWeight lab q (inl u) i * J.boundaryLinkWeight lab q (inl u) j - 100 * a) 0) =
      ∑ u ∈ univ.filter (fun u => labels u = none),
        max (G.boundaryLinkWeight labels q u i * G.boundaryLinkWeight labels q u j - 100 * a) 0 := by
    apply sum_congr rfl
    intro u hu
    have hnone := (mem_filter.mp hu).2
    have eq (l : Fin k) : J.boundaryLinkCopies lab (Sum.inl u) l = G.boundaryLinkCopies labels u l :=
      G.boundaryDetach_linkCopies labels copies anchor hubs hnone l
    simp only [boundaryLinkWeight, inl, Function.Embedding.coeFn_mk, eq]
  rw [heq]

/-- On detaching the large links the hypotheses for every local parity
switch follow from small degrees, bounded multiplicity and a small
exceptional set before detachment. -/
theorem boundaryDetach_switch_hypotheses [decE : DecidableEq E] {μ : ℕ}
    (one : 1 ≤ a * q) (hk : k ≤ 5)
    (full : ∀ u, labels u = none → G.degree u = q)
    (low : ∀ v, labels v ≠ none → (G.degree v : ℝ) ≤ a * q)
    (mult : G.maxMultiplicity ≤ μ)
    (small : (μ : ℝ) * (univ.filter fun v => labels v = none).card ≤ a * q) :
    let D := G.boundaryLargeCopies labels (a := a) (q := q)
    let J := G.privatizeEnds (G.boundaryDetachSide labels D)
    J.BoundarySwitchHypotheses (G.boundaryBalanceLabels labels D anchor) a q := by
  have decE_eq : decE = (fun e f : E => Classical.propDecidable (e = f)) := Subsingleton.elim _ _
  subst decE
  let D := G.boundaryLargeCopies labels (a := a) (q := q)
  let J := G.privatizeEnds (G.boundaryDetachSide labels D)
  let lab := G.boundaryBalanceLabels labels D anchor
  have hubs : ∀ e ∈ D, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e :=
    G.boundaryLargeCopies_hubs labels
  have old_degree (v : V) (h : labels v = none) : J.degree (.inl v) = G.degree v := by
    unfold degree
    congr 1
    ext e
    simp [J, G.boundaryDetach_inl_incides_iff labels D hubs, h]
  refine ⟨one, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, rfl, hv⟩ := (G.boundaryBalanceLabels_none_iff labels D anchor hubs w).mp hw
    exact (old_degree v hv).trans (full v hv)
  · intro w hw
    cases w with
    | inl v =>
      have hlow := low v (show labels v ≠ none from hw)
      have hdeg : J.degree (.inl v) ≤ G.degree v := by
        apply card_le_card
        intro e he
        exact G.mem_incidentEdges.mpr
          ((G.boundaryDetach_inl_incides_iff labels D hubs v e).mp (J.mem_incidentEdges.mp he)).1
      exact (by exact_mod_cast hdeg : (J.degree (.inl v) : ℝ) ≤ G.degree v).trans hlow
    | inr e =>
      exact (by exact_mod_cast G.privatized_private_degree_le_one (G.boundaryDetachSide labels D) e :
        (J.degree (.inr e) : ℝ) ≤ 1).trans one
  · intro w i v e hw hv hj hlarge
    obtain ⟨u, rfl, hu⟩ := (G.boundaryBalanceLabels_none_iff labels D anchor hubs w).mp hw
    have hlink : e ∈ J.boundaryLinkCopies lab (.inl u) i :=
      (J.mem_boundaryLinkCopies lab).mpr ⟨v, hv, hj⟩
    have hset : J.boundaryLinkCopies lab (.inl u) i = G.boundaryLinkCopies labels u i :=
      G.boundaryDetach_linkCopies labels D anchor hubs hu i
    change 8 * a * q ≤ ((J.boundaryLinkCopies lab (.inl u) i).card : ℝ) at hlarge
    rw [hset] at hlarge
    have he : e ∈ D := (G.mem_boundaryLargeCopies labels).mpr ⟨u, i, hu,
      (G.mem_boundaryLinkCopies labels).mp (hset ▸ hlink), hlarge⟩
    have hvInc : J.Incides v e := by rcases hj with ⟨_, ht⟩ | ⟨ht, _⟩; exacts [Or.inr ht, Or.inl ht]
    cases v with
    | inl z =>
      obtain ⟨_, hz | hd⟩ := (G.boundaryDetach_inl_incides_iff labels D hubs z e).mp hvInc
      · have htag : labels z = some i := hv
        simp [htag] at hz
      · exact (hd he).elim
    | inr z =>
      exact le_antisymm (G.privatized_private_degree_le_one (G.boundaryDetachSide labels D) z)
        (card_pos.mpr ⟨e, J.mem_incidentEdges.mpr hvInc⟩)
  · intro w hw
    obtain ⟨v, rfl, hv⟩ := (G.boundaryBalanceLabels_none_iff labels D anchor hubs w).mp hw
    have hset : J.boundaryOutsideLargeLinks lab a q (.inl v) = G.boundaryOutsideLargeLinks labels a q v := by
      ext e
      have hl (i : Fin k) : J.boundaryLinkCopies lab (.inl v) i = G.boundaryLinkCopies labels v i :=
        G.boundaryDetach_linkCopies labels D anchor hubs hv i
      have hi : J.Incides (.inl v) e ↔ G.Incides v e := by
        simpa only [J, hv, true_or, and_true] using G.boundaryDetach_inl_incides_iff labels D hubs v e
      unfold boundaryOutsideLargeLinks
      rw [mem_filter, mem_filter, J.mem_incidentEdges, G.mem_incidentEdges, hi]
      apply and_congr_right
      intro _
      apply not_congr
      apply exists_congr
      intro i
      rw [BoundaryLargeLink, BoundaryLargeLink, hl]
    rw [hset, ← G.toCFS_outsideLarge_eq]
    have hmult : G.toCFS.MultiplicityLE μ := fun u v => (G.toCFS_multiplicity u v).trans_le
      ((G.multiplicity_le_maxMultiplicity u v).trans mult)
    have few := G.toCFS.card_outsideLarge_le labels hmult small hk ((by norm_num : (0 : ℝ) ≤ 1).trans one) v
    simpa only [mul_assoc] using few

#audit_mathlib_axioms Stiebitz.Multigraph.boundaryDetach_switch_hypotheses
#audit_mathlib_axioms Stiebitz.Multigraph.boundaryDetach_switchGraph

end Detachment

end Stiebitz.Multigraph
