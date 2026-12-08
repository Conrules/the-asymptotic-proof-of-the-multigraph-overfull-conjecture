import StiebitzOverfull.Palette

namespace Stiebitz.Multigraph

open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E) {q : ℕ} {S : Finset E}

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem HasEndpoints.incides_left {u w : V} {e : E} (h : G.HasEndpoints u w e) : G.Incides u e := by
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  exacts [Or.inl h, Or.inr h]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem HasEndpoints.incides_right {u w : V} {e : E} (h : G.HasEndpoints u w e) : G.Incides w e :=
  (G.hasEndpoints_comm.mp h).incides_left G

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem HasEndpoints.of_incides {u w v : V} {e : E} (h : G.HasEndpoints u w e)
    (hv : G.Incides v e) : v = u ∨ v = w := by
  unfold HasEndpoints at h
  unfold Incides at hv
  rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases hv with hv | hv
  exacts [Or.inl (hv.symm.trans ht), Or.inr (hv.symm.trans hh),
    Or.inr (hv.symm.trans ht), Or.inl (hv.symm.trans hh)]

/-- Give a new colour to an edge with a private degree-one endpoint, using
a colour that was missing at its other endpoint. -/
theorem ColouringOn.recolour_private_copy (C : G.ColouringOn S q) (f : ↥S) {u leaf : V}
    (hends : G.HasEndpoints u leaf f) (hleaf : G.degree leaf ≤ 1) (c : Fin q)
    (hfree : c ∉ C.coloursAt u) :
    ∃ D : G.ColouringOn S q,
      D.colour f = c ∧ (∀ e, e ≠ f → D.colour e = C.colour e) ∧
      C.colour f ∉ D.coloursAt u ∧ ∀ v, v ≠ u → v ≠ leaf → D.coloursAt v = C.coloursAt v := by
  classical
  let colour (e : ↥S) := if e = f then c else C.colour e
  have hu := hends.incides_left G
  have hw := hends.incides_right G
  have hdegree (e : ↥S) (he : G.Incides leaf e) : e = f := by
    apply Subtype.ext
    exact (card_le_one.mp hleaf) _ (G.mem_incidentEdges.mpr he) _ (G.mem_incidentEdges.mpr hw)
  have hsafe (e : ↥S) (he : e ≠ f) (ha : (G.onEdges S).AdjacentEdges f e) : c ≠ C.colour e := by
    intro hc
    obtain ⟨v, hfv, hev⟩ := ha
    rcases hends.of_incides G hfv with rfl | rfl
    · exact hfree (C.mem_coloursAt.mpr ⟨e, hev, hc.symm⟩)
    · exact he (hdegree e hev)
  let D : G.ColouringOn S q := ⟨colour, by
    intro e g hne hadj heq
    by_cases hef : e = f
    · subst e
      exact hsafe g hne.symm hadj (by simpa [colour, hne.symm] using heq)
    · by_cases hgf : g = f
      · subst g
        exact hsafe e hef ((G.onEdges S).adjacentEdges_comm.mp hadj) (by simpa [colour, hef] using heq.symm)
      · exact C.proper hne hadj (by simpa [colour, hef, hgf] using heq)⟩
  have hD_eq : D.colour f = c := if_pos rfl
  have hD_other (e : ↥S) (he : e ≠ f) : D.colour e = C.colour e := if_neg he
  refine ⟨D, hD_eq, hD_other, ?_, ?_⟩
  · intro hused
    obtain ⟨e, hei, hec⟩ := D.mem_coloursAt.mp hused
    by_cases h : e = f
    · subst e
      rw [hD_eq] at hec
      exact hfree (C.mem_coloursAt.mpr ⟨f, hu, hec.symm⟩)
    · rw [hD_other _ h] at hec
      exact C.proper h ⟨u, hei, hu⟩ hec
  · intro v hv hl
    have hne {e : ↥S} (he : G.Incides v e) : e ≠ f := by
      intro h
      subst e
      exact (hends.of_incides G he).elim hv hl
    ext i
    constructor
    · intro h
      obtain ⟨e, he, hc⟩ := D.mem_coloursAt.mp h
      exact C.mem_coloursAt.mpr ⟨e, he, (hD_other e (hne he)).symm.trans hc⟩
    · intro h
      obtain ⟨e, he, hc⟩ := C.mem_coloursAt.mp h
      exact D.mem_coloursAt.mpr ⟨e, he, (hD_other e (hne he)).trans hc⟩

/-- Either the required colour is already missing, or a pendant edge can
give it up. The private endpoint must avoid the other endpoint of the
edge that will ultimately be inserted. -/
def ColouringOn.PrivateRerouteReady (C : G.ColouringOn S q) (u other : V) (colour : Fin q) : Prop :=
  colour ∉ C.coloursAt u ∨
    ∃ f : ↥S, ∃ leaf : V, G.HasEndpoints u leaf f ∧ leaf ≠ other ∧ G.degree leaf ≤ 1 ∧
      C.colour f = colour ∧ ∃ spare : Fin q, spare ∉ C.coloursAt u

theorem ColouringOn.free_colour_with_private_reroute (C : G.ColouringOn S q) {u other : V}
    (hne : u ≠ other) (colour : Fin q) (hready : C.PrivateRerouteReady G u other colour) :
    ∃ D : G.ColouringOn S q, colour ∉ D.coloursAt u ∧ D.coloursAt other = C.coloursAt other ∧
      ∀ e : ↥S, G.Incides other e → D.colour e = C.colour e := by
  rcases hready with h | ⟨f, leaf, hends, hleaf, hdeg, hcol, spare, hspare⟩
  · exact ⟨C, h, rfl, fun _ _ => rfl⟩
  · obtain ⟨D, _, hD, hfree, hpal⟩ := C.recolour_private_copy G f hends hdeg spare hspare
    refine ⟨D, hcol ▸ hfree, hpal _ hne.symm hleaf.symm, ?_⟩
    intro e hei
    apply hD e
    intro he
    subst e
    exact (hends.of_incides G hei).elim hne.symm hleaf.symm

/-- With the allowed private reroute, every changed old copy has the chosen
colour before the reroute and one common spare colour afterwards. -/
theorem ColouringOn.free_private_tracked_with_spare (C : G.ColouringOn S q) {u other : V}
    (hne : u ≠ other) (colour : Fin q) (hready : C.PrivateRerouteReady G u other colour) :
    ∃ D : G.ColouringOn S q, ∃ spare : Fin q,
      (spare = colour ∨ colour ∈ C.coloursAt u ∧ spare ∉ C.coloursAt u) ∧
      colour ∉ D.coloursAt u ∧ D.coloursAt other = C.coloursAt other ∧
      (∀ e : ↥S, G.Incides other e → D.colour e = C.colour e) ∧
      ∀ e : ↥S, D.colour e ≠ C.colour e → C.colour e = colour ∧ D.colour e = spare := by
  rcases hready with h | ⟨f, leaf, hends, hleaf, hdeg, hcol, spare, hspare⟩
  · exact ⟨C, colour, Or.inl rfl, h, rfl, fun _ _ => rfl, fun _ hh => (hh rfl).elim⟩
  · obtain ⟨D, hDAt, hD, hfree, hpal⟩ := C.recolour_private_copy G f hends hdeg spare hspare
    refine ⟨D, spare, Or.inr ⟨C.mem_coloursAt.mpr ⟨f, hends.incides_left G, hcol⟩, hspare⟩,
      hcol ▸ hfree, hpal _ hne.symm hleaf.symm, ?_, ?_⟩
    · intro e hei
      apply hD e
      intro he
      subst e
      exact (hends.of_incides G hei).elim hne.symm hleaf.symm
    · intro e he
      by_cases hef : e = f
      · subst e
        exact ⟨hcol, hDAt⟩
      · exact (he (hD e hef)).elim

theorem ColouringOn.free_private_tracked (C : G.ColouringOn S q) {u other : V}
    (hne : u ≠ other) (colour : Fin q) (hready : C.PrivateRerouteReady G u other colour) :
    ∃ D : G.ColouringOn S q, ∃ spare : Fin q,
      colour ∉ D.coloursAt u ∧ D.coloursAt other = C.coloursAt other ∧
      (∀ e : ↥S, G.Incides other e → D.colour e = C.colour e) ∧
      ∀ e : ↥S, D.colour e ≠ C.colour e → C.colour e = colour ∧ D.colour e = spare := by
  obtain ⟨D, spare, _, hD⟩ := C.free_private_tracked_with_spare G hne colour hready
  exact ⟨D, spare, hD⟩

omit [Fintype E] in
/-- Add an edge with an available colour and preserve each old assigned colour. -/
theorem ColouringOn.extend_edge_with_colour (C : G.ColouringOn S q) {e : E} (he : e ∉ S)
    (colour : Fin q) (hfree : ∀ v, G.Incides v e → colour ∉ C.coloursAt v) :
    ∃ D : G.ColouringOn (S ∪ {e}) q,
      D.colour ⟨e, mem_union_right _ (mem_singleton_self _)⟩ = colour ∧
      ∀ f : ↥S, D.colour ⟨f, mem_union_left _ f.property⟩ = C.colour f := by
  classical
  let J : G.ColouringOn {e} q := ⟨fun _ => colour, by
    intro f g hne _ _
    exact hne (Subtype.ext ((mem_singleton.mp f.property).trans (mem_singleton.mp g.property).symm))⟩
  have hd : Disjoint S {e} := by simpa using he
  have hp (v : V) : Disjoint (C.coloursAt v) (J.coloursAt v) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨f, hinc, hcolour⟩ := J.mem_coloursAt.mp hj
    have h : (f : E) = e := mem_singleton.mp f.property
    change colour = i at hcolour
    exact hfree v (h ▸ hinc) (hcolour.symm ▸ hi)
  refine ⟨C.merge J hd hp, ?_, ?_⟩
  · exact C.merge_colour_right J hd hp ⟨e, mem_singleton_self _⟩
  · intro f
    exact C.merge_colour_left J hd hp f

omit [Fintype E] in
/-- Add an old edge with a colour available at both endpoints. -/
theorem ColouringOn.can_add_edge_with_colour (C : G.ColouringOn S q) {e : E} (he : e ∉ S)
    (colour : Fin q) (hfree : ∀ v, G.Incides v e → colour ∉ C.coloursAt v) :
    (G.onEdges (insert e S)).EdgeColorable q := by
  obtain ⟨W, _, _⟩ := C.extend_edge_with_colour G he colour hfree
  have hs : insert e S = S ∪ {e} := by ext x; simp
  rw [hs]
  exact ⟨W.colour, W.proper⟩

/-- Complete the starting boundary colouring if each endpoint of the
missing edge can either use the chosen colour or free it at a private end. -/
theorem colourable_after_private_reroutes (e : E) (C : G.ColouringOn (univ.erase e) q) (colour : Fin q)
    (hleft : C.PrivateRerouteReady G (G.tail e) (G.head e) colour)
    (hright : C.PrivateRerouteReady G (G.head e) (G.tail e) colour) : G.EdgeColorable q := by
  obtain ⟨D, hleft', hpalette, hkeep⟩ := C.free_colour_with_private_reroute G (G.loopless e) colour hleft
  have hright' : D.PrivateRerouteReady G (G.head e) (G.tail e) colour := by
    rcases hright with h | ⟨f, leaf, hf, hp, hdeg, hcol, spare, hspare⟩
    · exact Or.inl (hpalette.symm ▸ h)
    · exact Or.inr ⟨f, leaf, hf, hp, hdeg, (hkeep f (hf.incides_left G)).trans hcol, spare, hpalette.symm ▸ hspare⟩
  obtain ⟨F, hright'', hpalLeft, _⟩ := D.free_colour_with_private_reroute G (G.loopless e).symm colour hright'
  have hleft'' : colour ∉ F.coloursAt (G.tail e) := hpalLeft.symm ▸ hleft'
  have hfull : (G.onEdges (insert e (univ.erase e))).EdgeColorable q := by
    apply F.can_add_edge_with_colour G (notMem_erase _ _) colour
    intro v hv
    rcases hv with h | h
    · exact h ▸ hleft''
    · exact h ▸ hright''
  rw [insert_erase (mem_univ _)] at hfull
  exact (G.onEdges_univ_colorable_iff q).mp hfull

/-- After the two private reroutes and the single missing copy are coloured,
only the inserted colour and the two spare colours have changed edge sets. -/
theorem colourable_after_private_reroutes_with_spares (e : E)
    (C : G.ColouringOn (univ.erase e) q) (colour : Fin q)
    (hleft : C.PrivateRerouteReady G (G.tail e) (G.head e) colour)
    (hright : C.PrivateRerouteReady G (G.head e) (G.tail e) colour) :
    ∃ d : E → Fin q, G.ProperColoring d ∧ d e = colour ∧ ∃ spareLeft spareRight : Fin q,
      (spareLeft = colour ∨ colour ∈ C.coloursAt (G.tail e) ∧ spareLeft ∉ C.coloursAt (G.tail e)) ∧
      (spareRight = colour ∨ colour ∈ C.coloursAt (G.head e) ∧ spareRight ∉ C.coloursAt (G.head e)) ∧
      ∀ f : ↥((univ : Finset E).erase e), d f ≠ C.colour f →
        C.colour f = colour ∧ (d f = spareLeft ∨ d f = spareRight) := by
  classical
  obtain ⟨D, spareLeft, hspareLeft, hleft', hpalette, hkeep, hchangeL⟩ :=
    C.free_private_tracked_with_spare G (G.loopless e) colour hleft
  have hright' : D.PrivateRerouteReady G (G.head e) (G.tail e) colour := by
    rcases hright with h | ⟨f, leaf, hf, hp, hdeg, hcol, spare, hspare⟩
    · exact Or.inl (hpalette.symm ▸ h)
    · exact Or.inr ⟨f, leaf, hf, hp, hdeg, (hkeep f (hf.incides_left G)).trans hcol, spare, hpalette.symm ▸ hspare⟩
  obtain ⟨F, spareRight, hspareRight, hright'', hpalLeft, _, hchangeR⟩ :=
    D.free_private_tracked_with_spare G (G.loopless e).symm colour hright'
  rw [hpalette] at hspareRight
  have hleft'' : colour ∉ F.coloursAt (G.tail e) := hpalLeft.symm ▸ hleft'
  have hfree (v : V) (hv : G.Incides v e) : colour ∉ F.coloursAt v := by
    rcases hv with h | h
    · exact h ▸ hleft''
    · exact h ▸ hright''
  obtain ⟨W, hWe, hWrest⟩ := F.extend_edge_with_colour G (notMem_erase _ _) colour hfree
  let T : Finset E := univ.erase e ∪ {e}
  have hT : T = univ := by ext f; by_cases hf : f = e <;> simp [T, hf]
  let copy (f : E) : ↥T := ⟨f, by rw [hT]; exact mem_univ _⟩
  let emb : G.Embedding (G.onEdges T) := ⟨Function.Embedding.refl _,
    ⟨copy, fun _ _ h => congrArg Subtype.val h⟩, fun _ => rfl, fun _ => rfl⟩
  let d (f : E) := W.colour (copy f)
  have hd : G.ProperColoring d := emb.properColoring W.proper
  have hde : d e = colour := hWe
  refine ⟨d, hd, hde, spareLeft, spareRight, hspareLeft, hspareRight, ?_⟩
  intro f h
  have heq : d f = F.colour f := hWrest f
  rw [heq] at h ⊢
  by_cases hFD : F.colour f = D.colour f
  · have hDC : D.colour f ≠ C.colour f := fun he => h (hFD.trans he)
    exact ⟨(hchangeL f hDC).1, Or.inl (hFD.trans (hchangeL f hDC).2)⟩
  · obtain ⟨hDt, hFr⟩ := hchangeR f hFD
    by_cases hDC : D.colour f = C.colour f
    · exact ⟨hDC.symm.trans hDt, Or.inr hFr⟩
    · exact ⟨(hchangeL f hDC).1, Or.inr hFr⟩

theorem colourable_after_private_reroutes_tracked (e : E)
    (C : G.ColouringOn (univ.erase e) q) (colour : Fin q)
    (hleft : C.PrivateRerouteReady G (G.tail e) (G.head e) colour)
    (hright : C.PrivateRerouteReady G (G.head e) (G.tail e) colour) :
    ∃ d : E → Fin q, G.ProperColoring d ∧ d e = colour ∧ ∃ spareLeft spareRight : Fin q,
      ∀ f : ↥((univ : Finset E).erase e), d f ≠ C.colour f →
        C.colour f = colour ∧ (d f = spareLeft ∨ d f = spareRight) := by
  obtain ⟨d, hd, he, l, r, _, _, hchange⟩ := G.colourable_after_private_reroutes_with_spares e C colour hleft hright
  exact ⟨d, hd, he, l, r, hchange⟩

end Stiebitz.Multigraph
