import StiebitzOverfull.SharpnessDelete

/-! Restoring a proper q-colouring after deleting one vertex of an even q-regular graph. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Multigraph V E)

private def missing {q : ℕ} (c : E → Fin q) (v : V) : Finset (Fin q) :=
  univ \ (G.incidentEdges v).image c

omit [Fintype V] in
private theorem mem_missing {q : ℕ} (c : E → Fin q) (v : V) (i : Fin q) :
    i ∈ G.missing c v ↔ ∀ e, G.Incides v e → c e ≠ i := by
  simp only [missing, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
    G.mem_incidentEdges, not_exists, not_and]

omit [Fintype V] in
private theorem card_missing {q : ℕ} {c : E → Fin q} (hc : G.ProperColoring c) (v : V) :
    (G.missing c v).card + G.degree v = q := by
  have hi : Set.InjOn c (G.incidentEdges v : Set E) := by
    intro a ha b hb hcol
    by_contra hn
    exact hc hn ⟨v, G.mem_incidentEdges.mp ha, G.mem_incidentEdges.mp hb⟩ hcol
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((G.incidentEdges v).image c))
  rw [Finset.card_image_of_injOn hi, Finset.card_univ, Fintype.card_fin] at h
  exact h

private theorem missing_disjoint {q m : ℕ} {c : E → Fin q} (hc : G.ProperColoring c)
    (hV : G.order = 2 * m + 1) (hE : Fintype.card E = q * m)
    {v w : V} (hn : v ≠ w) {i : Fin q}
    (hv : i ∈ G.missing c v) (hw : i ∈ G.missing c w) : False := by
  let A := univ.filter (fun e : E => c e = i)
  have hA : A.card = m := by
    have hhc := color_inside_of_tight_odd hc
      (S := (univ : Finset V)) (m := m)
      (by simpa [order] using hV) (by simpa [insideEdges] using hE) i
    simpa [A, insideEdges] using hhc
  let T := (univ.erase v).erase w
  have hT : T.card = G.order - 2 := by
    have hw' : w ∈ (univ : Finset V).erase v := Finset.mem_erase.mpr ⟨Ne.symm hn, Finset.mem_univ _⟩
    change ((univ.erase v).erase w).card = _
    rw [Finset.card_erase_of_mem hw', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp only [order]
    omega
  have hmatch : G.EdgeMatching A := by
    intro e f he hf hnef ha
    exact hc hnef ha ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
  have hsub : A ⊆ G.insideEdges T := by
    intro e he
    have hcol := (Finset.mem_filter.mp he).2
    have hv' : ¬ G.Incides v e := fun h => (G.mem_missing c v i).mp hv e h hcol
    have hw' : ¬ G.Incides w e := fun h => (G.mem_missing c w i).mp hw e h hcol
    apply G.mem_insideEdges.mpr
    exact ⟨Finset.mem_erase.mpr ⟨fun h => hw' (Or.inl h),
        Finset.mem_erase.mpr ⟨fun h => hv' (Or.inl h), Finset.mem_univ _⟩⟩,
      Finset.mem_erase.mpr ⟨fun h => hw' (Or.inr h),
        Finset.mem_erase.mpr ⟨fun h => hv' (Or.inr h), Finset.mem_univ _⟩⟩⟩
  have hh := hmatch.two_card_le_of_inside G hsub
  -- If the two vertices exist then the ambient order is at least two.
  have htwo : 2 ≤ G.order := by
    have : Nontrivial V := ⟨⟨v,w,hn⟩⟩
    exact Fintype.one_lt_card
  omega

variable (r : V)

private def farEndpoint (e : E) (_h : G.Incides r e) : SurvivingVertex r :=
  if ht : G.tail e = r then
    ⟨G.head e, fun hh => G.loopless e (ht.trans hh.symm)⟩
  else ⟨G.tail e, ht⟩

omit [Fintype V] [Fintype E] in
private theorem incident_farEndpoint (e : E) (h : G.Incides r e) :
    G.Incides (G.farEndpoint r e h).val e := by
  unfold farEndpoint
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [Fintype V] [Fintype E] in
private theorem incides_removed_iff (e : E) (h : G.Incides r e) (v : V) :
    G.Incides v e ↔ v = r ∨ v = (G.farEndpoint r e h).val := by
  by_cases ht : G.tail e = r
  · simp [farEndpoint, Incides, ht, eq_comm]
  · have hh : G.head e = r := h.resolve_left ht
    simp [farEndpoint, Incides, ht, hh, eq_comm, or_comm]

private theorem even_regular_edge_card {q m : ℕ} (hreg : G.Regular q)
    (hV : G.order = 2 * (m + 1)) : Fintype.card E = q * (m + 1) := by
  have h := hreg.twice_inside_add_cut G (univ : Finset V)
  simp [insideEdges, cutEdges, betweenEdges] at h
  change 2 * Fintype.card E = q * G.order at h
  rw [hV] at h
  rw [show q * (2 * (m + 1)) = 2 * (q * (m + 1)) by ring] at h
  omega

/-- If an even regular graph with one vertex deleted has a q-colouring, it extends to
    the whole graph. Every colour is missing at at most one surviving vertex. -/
theorem edgeColorable_of_delete_even_regular {q : ℕ} (hreg : G.Regular q)
    (heven : Even G.order) (hc : (G.deleteVertex r).EdgeColorable q) : G.EdgeColorable q := by
  classical
  let H := G.deleteVertex r
  obtain ⟨c, hc⟩ := hc
  obtain ⟨k, hk⟩ := heven
  let m := k - 1
  have hpos : 0 < G.order := Fintype.card_pos_iff.mpr ⟨r⟩
  have hV : G.order = 2 * (m + 1) := by dsimp [m]; omega
  have h_oldV : H.order = 2 * m + 1 := by
    dsimp [H]
    rw [G.order_delete r, hV]
    omega
  have h_oldE : Fintype.card (G.SurvivingCopy r) = q * m := by
    rw [G.card_delete_copies r, G.even_regular_edge_card hreg hV, hreg r]
    rw [show q * (m + 1) = q * m + q by ring]
    exact Nat.add_sub_cancel_right _ _
  let lost : SurvivingVertex r → Finset E := fun v => (G.incidentEdges v.val).filter (G.Incides r)
  let send : ∀ v, lost v ≃ H.missing c v := fun v =>
    Finset.equivOfCardEq (by
      have h₁ := H.card_missing hc v
      have h₂ := G.delete_degree_add_lost r v
      change H.degree v + (lost v).card = _ at h₂
      rw [hreg v.val] at h₂
      omega)
  let endpt := fun e (he : G.Incides r e) => G.farEndpoint r e he
  have he_lost (e : E) (he : G.Incides r e) : e ∈ lost (endpt e he) := by
    exact Finset.mem_filter.mpr ⟨G.mem_incidentEdges.mpr (G.incident_farEndpoint r e he), he⟩
  let new := fun e (he : G.Incides r e) => send (endpt e he) ⟨e, he_lost e he⟩
  let col : E → Fin q := fun e => if he : G.Incides r e then (new e he).val else c ⟨e,he⟩
  refine ⟨col, ?_⟩
  intro a b hne hadj hcol
  obtain ⟨v, ha, hb⟩ := hadj
  have hmix (a b : E) (ha₀ : G.Incides r a) (hb₀ : ¬ G.Incides r b)
      (ha : G.Incides v a) (hb : G.Incides v b) :
      (new a ha₀).val ≠ c ⟨b,hb₀⟩ := by
    have hv : v ≠ r := fun he => hb₀ (he ▸ hb)
    have hv_end : v = (endpt a ha₀).val := ((G.incides_removed_iff r a ha₀ v).mp ha).resolve_left hv
    have hb_end : H.Incides (endpt a ha₀) ⟨b,hb₀⟩ :=
      (G.delete_incides_iff r _ _).mpr (hv_end ▸ hb)
    have hn := (H.mem_missing c (endpt a ha₀) _).mp (new a ha₀).property _ hb_end
    exact Ne.symm hn
  by_cases ha₀ : G.Incides r a <;> by_cases hb₀ : G.Incides r b
  · simp only [col, dif_pos ha₀, dif_pos hb₀] at hcol
    by_cases h : endpt a ha₀ = endpt b hb₀
    · have hinj (u w : SurvivingVertex r) (e : lost u) (f : lost w)
          (huw : u = w) (hcol : (send u e).val = (send w f).val) : e.val = f.val := by
        subst w
        exact congrArg Subtype.val ((send u).injective (Subtype.ext hcol))
      exact hne (hinj _ _ ⟨a, he_lost a ha₀⟩ ⟨b, he_lost b hb₀⟩ h hcol)
    · exact H.missing_disjoint hc h_oldV h_oldE h (new a ha₀).property
        (hcol.symm ▸ (new b hb₀).property)
  · simp only [col, dif_pos ha₀, dif_neg hb₀] at hcol
    exact hmix a b ha₀ hb₀ ha hb hcol
  · simp only [col, dif_neg ha₀, dif_pos hb₀] at hcol
    exact hmix b a hb₀ ha₀ hb ha hcol.symm
  · simp only [col, dif_neg ha₀, dif_neg hb₀] at hcol
    have hv : v ≠ r := fun he => ha₀ (he ▸ ha)
    exact hc (fun he => hne (congrArg Subtype.val he))
      ⟨⟨v,hv⟩, (G.delete_incides_iff r _ _).mpr ha, (G.delete_incides_iff r _ _).mpr hb⟩ hcol

end Stiebitz.Multigraph

