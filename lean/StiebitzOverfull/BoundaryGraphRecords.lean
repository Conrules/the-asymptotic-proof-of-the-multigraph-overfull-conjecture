import StiebitzOverfull.BoundaryRecordSelection
import StiebitzOverfull.SimpleBridge

/-! Construct the Appendix B records from actual crossing copies. The cost
is controlled by the total crossing degrees at heavy exceptional vertices.
The subsequent loss at unlocked vertices is at most the multiplicity bound
times the number of reassigned vertices. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E L : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  [DecidableEq L] (G : Multigraph V E)

def BoundaryCrosses (assigned : V → L) (e : E) : Prop :=
  assigned (G.tail e) ≠ assigned (G.head e)

noncomputable def boundaryCrossingAt (assigned : V → L) (copies : Finset E) (u : V) : Finset E :=
  copies.filter fun e => G.Incides u e ∧ G.BoundaryCrosses assigned e

def boundaryOppositeEndpoint (u : V) (e : E) : V :=
  if G.tail e = u then G.head e else G.tail e

/-- Each record entry names the heavy vertex and the assignment of its
neighbour on the crossing copy of this colour. -/
noncomputable def boundaryGraphRecord {q : ℕ} (assigned : V → L) (heavy : Finset V)
    (colour : E → Fin q) (x : Fin q) : Finset (V × L) :=
  heavy.biUnion fun u =>
    ((G.boundaryCrossingAt assigned univ u).filter fun e => colour e = x).image
      (fun e => (u, assigned (G.boundaryOppositeEndpoint u e)))

omit [Fintype V] [DecidableEq E] in
/-- Counting all entries over the colours loses nothing beyond the sum
of the crossing degrees at the corresponding heavy vertices. -/
theorem boundaryGraphRecord_total {q : ℕ} (assigned : V → L) (heavy : Finset V)
    (colour : E → Fin q) :
    ∑ x, (G.boundaryGraphRecord assigned heavy colour x).card ≤
      ∑ u ∈ heavy, (G.boundaryCrossingAt assigned univ u).card := by
  calc
    _ ≤ ∑ x : Fin q, ∑ u ∈ heavy,
        ((G.boundaryCrossingAt assigned univ u).filter fun e => colour e = x).card := by
      apply sum_le_sum
      intro x _
      refine card_biUnion_le.trans ?_
      exact sum_le_sum (fun u _ => card_image_le)
    _ = ∑ u ∈ heavy, ∑ x : Fin q,
        ((G.boundaryCrossingAt assigned univ u).filter fun e => colour e = x).card := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      exact (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

omit [DecidableEq L] in
/-- There are at most μ |S|² copies internal to the vertices in S. -/
theorem boundaryRecord_internal_copy_bound (S : Finset V) {μ : ℕ} (cap : G.maxMultiplicity ≤ μ) :
    (G.insideEdges S).card ≤ μ * S.card^2 := by
  have hcover : G.insideEdges S ⊆ (S ×ˢ S).biUnion (fun p => G.edgesBetween p.1 p.2) := by
    intro e he
    obtain ⟨ht, hh⟩ := G.mem_insideEdges.mp he
    exact mem_biUnion.mpr ⟨(G.tail e, G.head e), mem_product.mpr ⟨ht, hh⟩,
      G.mem_edgesBetween.mpr (Or.inl ⟨rfl,rfl⟩)⟩
  calc
    _ ≤ ((S ×ˢ S).biUnion (fun p => G.edgesBetween p.1 p.2)).card := card_le_card hcover
    _ ≤ ∑ p ∈ (S ×ˢ S), (G.edgesBetween p.1 p.2).card := card_biUnion_le
    _ ≤ ∑ _p ∈ (S ×ˢ S), μ := sum_le_sum fun p _ => (G.multiplicity_le_maxMultiplicity p.1 p.2).trans cap
    _ = _ := by simp [card_product, pow_two, mul_comm]

omit [DecidableEq E] [DecidableEq L] in
/-- Discarding every colour of an edge between two locked vertices costs
at most μ M² colours when the set of requirements has size at most M. -/
theorem boundaryRecord_discard_cost {q μ : ℕ} (colour : E → Fin q)
    (requirements : Finset (V × L)) (hsize : requirements.card ≤ boundaryRecordLimit)
    (cap : G.maxMultiplicity ≤ μ) :
    (((G.insideEdges (requirements.image Prod.fst)).image colour).card : ℚ) ≤
      (μ : ℚ) * (boundaryRecordLimit : ℚ)^2 := by
  have hlock := card_image_le (s := requirements) (f := Prod.fst)
  have hlock' := hlock.trans hsize
  have hcost := G.boundaryRecord_internal_copy_bound (requirements.image Prod.fst) cap
  have hpow := Nat.pow_le_pow_left hlock' 2
  have h := (card_image_le (s := G.insideEdges (requirements.image Prod.fst)) (f := colour)).trans
    (hcost.trans (Nat.mul_le_mul_left μ hpow))
  exact_mod_cast h

omit [Fintype V] [DecidableEq E] in
/-- At a heavy vertex the degree in the selected crossing colours is at
most the number of selected records mentioning that vertex. -/
theorem boundaryRecord_selected_degree {q : ℕ} [Fintype L]
    (assigned : V → L) (heavy : Finset V) (colour : E → Fin q) (proper : G.ProperColoring colour)
    (chosen : Finset (Fin q)) {u : V} (hu : u ∈ heavy) :
    (G.boundaryCrossingAt assigned (univ.filter fun e => colour e ∈ chosen) u).card ≤
      (chosen.filter fun x => ¬ Disjoint ({u} ×ˢ (univ : Finset L))
        (G.boundaryGraphRecord assigned heavy colour x)).card := by
  let S := G.boundaryCrossingAt assigned (univ.filter fun e => colour e ∈ chosen) u
  have inj : Set.InjOn colour S := by
    intro e he f hf hsame
    by_contra hn
    exact proper hn ⟨u, (mem_filter.mp he).2.1, (mem_filter.mp hf).2.1⟩ hsame
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro x hx
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  obtain ⟨hec, hei, hex⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨(mem_filter.mp hec).2, ?_⟩
  intro hd
  have hm : (u, assigned (G.boundaryOppositeEndpoint u e)) ∈
      G.boundaryGraphRecord assigned heavy colour (colour e) := by
    refine mem_biUnion.mpr ⟨u, hu, mem_image.mpr ⟨e, ?_, rfl⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hei, hex⟩, rfl⟩
  exact (Finset.disjoint_left.mp hd) (mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩) hm

omit [DecidableEq L] in
/-- For an unlocked vertex, changing the assignments of the locked vertices
can introduce at most μ times their number of new crossing copies. -/
theorem boundaryRecord_reassignment_bound (old new : V → L) (copies : Finset E) (locked : Finset V)
    (same : ∀ v ∉ locked, new v = old v) {μ : ℕ} (cap : G.maxMultiplicity ≤ μ)
    {u : V} (hu : u ∉ locked) :
    (G.boundaryCrossingAt new copies u).card ≤
      (G.boundaryCrossingAt old copies u).card + μ * locked.card := by
  let affected := locked.biUnion (G.edgesBetween u)
  have hsub : G.boundaryCrossingAt new copies u ⊆ G.boundaryCrossingAt old copies u ∪ affected := by
    intro e he
    obtain ⟨heC, heU, hcross⟩ := mem_filter.mp he
    by_cases h : G.BoundaryCrosses old e
    · exact mem_union_left _ (mem_filter.mpr ⟨heC, heU, h⟩)
    · apply mem_union_right
      rcases heU with ht | hh
      · have hl : G.head e ∈ locked := by
          by_contra hl
          apply h
          unfold BoundaryCrosses at hcross ⊢
          rw [same _ (ht ▸ hu), same _ hl] at hcross
          exact hcross
        exact mem_biUnion.mpr ⟨G.head e, hl, G.mem_edgesBetween.mpr (Or.inl ⟨ht,rfl⟩)⟩
      · have hl : G.tail e ∈ locked := by
          by_contra hl
          apply h
          unfold BoundaryCrosses at hcross ⊢
          rw [same _ hl, same _ (hh ▸ hu)] at hcross
          exact hcross
        exact mem_biUnion.mpr ⟨G.tail e, hl, G.mem_edgesBetween.mpr (Or.inr ⟨rfl,hh⟩)⟩
  have ha : affected.card ≤ μ * locked.card := by
    calc
      _ ≤ ∑ v ∈ locked, (G.edgesBetween u v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ locked, μ := sum_le_sum fun v _ => (G.multiplicity_le_maxMultiplicity u v).trans cap
      _ = _ := by simp [mul_comm]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ha _))

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Assign a locked vertex to a label prescribed by its record, leaving all
other assignments unchanged. -/
noncomputable def boundaryReassign (assigned : V → L) (requirements : Finset (V × L)) (u : V) : L :=
  if h : ∃ ℓ, (u, ℓ) ∈ requirements then h.choose else assigned u

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq L] in
theorem boundaryReassign_notMem (assigned : V → L) (requirements : Finset (V × L))
    {u : V} (hu : u ∉ requirements.image Prod.fst) :
    boundaryReassign assigned requirements u = assigned u := by
  apply dif_neg
  rintro ⟨ℓ,hℓ⟩
  exact hu (mem_image.mpr ⟨(u,ℓ),hℓ,rfl⟩)

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq L] in
theorem boundaryReassign_mem (assigned : V → L) (requirements : Finset (V × L))
    {u : V} (hu : u ∈ requirements.image Prod.fst) :
    (u, boundaryReassign assigned requirements u) ∈ requirements := by
  obtain ⟨⟨v,ℓ⟩,hv, hvu⟩ := mem_image.mp hu
  dsimp only at hvu
  subst v
  have h : ∃ l, (u, l) ∈ requirements := ⟨_,hv⟩
  rw [boundaryReassign, dif_pos h]
  exact h.choose_spec

omit [Fintype V] [DecidableEq E] in
/-- A locked vertex has no selected crossing copy after reassignment. Every
selected record prescribes its new label, and the copies joining two locked
vertices have no selected colour. -/
theorem boundaryRecord_locked_vertex_zero {q : ℕ} (assigned : V → L) (heavy : Finset V)
    (colour : E → Fin q) (proper : G.ProperColoring colour)
    (chosen : Finset (Fin q)) (requirements : Finset (V × L))
    (keep : ∀ x ∈ chosen, requirements ⊆ G.boundaryGraphRecord assigned heavy colour x)
    (drop : ∀ e ∈ G.insideEdges (requirements.image Prod.fst), colour e ∉ chosen)
    {u : V} (hu : u ∈ requirements.image Prod.fst) :
    G.boundaryCrossingAt (boundaryReassign assigned requirements)
      (univ.filter fun e => colour e ∈ chosen) u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨hc, hei, hex⟩ := mem_filter.mp he
  have hc' := (mem_filter.mp hc).2
  have hr := keep (colour e) hc' (boundaryReassign_mem assigned requirements hu)
  obtain ⟨v,hv,hvR⟩ := mem_biUnion.mp hr
  obtain ⟨e',he',heq⟩ := mem_image.mp hvR
  have hvu : v = u := congrArg Prod.fst heq
  subst v
  obtain ⟨he', hcolour⟩ := mem_filter.mp he'
  obtain ⟨_, he'i, _⟩ := mem_filter.mp he'
  have : e' = e := by
    by_contra hn
    exact proper hn ⟨u, he'i, hei⟩ hcolour
  subst e'
  have hassign : assigned (G.boundaryOppositeEndpoint u e) = boundaryReassign assigned requirements u :=
    congrArg Prod.snd heq
  rcases hei with ht | hh
  · have hout : G.head e ∉ requirements.image Prod.fst := by
      intro h
      exact drop e (G.mem_insideEdges.mpr ⟨ht.symm ▸ hu, h⟩) hc'
    unfold BoundaryCrosses at hex
    rw [ht, boundaryReassign_notMem assigned requirements hout] at hex
    rw [boundaryOppositeEndpoint, if_pos ht] at hassign
    exact hex hassign.symm
  · have hout : G.tail e ∉ requirements.image Prod.fst := by
      intro h
      exact drop e (G.mem_insideEdges.mpr ⟨h, hh.symm ▸ hu⟩) hc'
    have hn : G.tail e ≠ u := fun h => G.loopless e (h.trans hh.symm)
    unfold BoundaryCrosses at hex
    rw [hh, boundaryReassign_notMem assigned requirements hout] at hex
    rw [boundaryOppositeEndpoint, if_neg hn] at hassign
    exact hex hassign

/-- Choose the actual moved vertices and candidate colours before pairing
the odd labels. Any subsequent subcollection keeping at least a third of
the candidates satisfies the crossing-degree bound on the moved graph. -/
theorem boundaryGraph_prepare_low_crossing_degree [Fintype L] {q μ : ℕ}
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (assigned : V → L) (heavy : Finset V) (colour : E → Fin q)
    (proper : G.ProperColoring colour) (cap : G.maxMultiplicity ≤ μ) (smallLabels : Fintype.card L ≤ 5)
    (hheavy : ∑ u ∈ heavy, (G.boundaryCrossingAt assigned univ u).card ≤ 120000 * q)
    (hlight : ∀ u ∉ heavy, ((G.boundaryCrossingAt assigned univ u).card : ℚ) ≤
      10001 * boundaryEdgeFraction * (q : ℚ))
    (marked leaf : Finset (Fin q)) (hmark : marked.card ≤ 3)
    (hleaf : (leaf.card : ℚ) ≤ boundaryEdgeFraction * q) :
    ∃ (requirements : Finset (V × L)) (reserve : Finset (Fin q)),
      requirements.card ≤ boundaryRecordLimit ∧
      requirements.image Prod.fst ⊆ heavy ∧
      3 * boundaryReserveFraction * (q : ℚ) ≤ reserve.card ∧
      (∀ x ∈ reserve, requirements ⊆ G.boundaryGraphRecord assigned heavy colour x ∧
        x ∉ marked ∧ x ∉ leaf) ∧
      (∀ e ∈ G.insideEdges (requirements.image Prod.fst), colour e ∉ reserve) ∧
      ∀ chosen : Finset (Fin q), chosen ⊆ reserve → reserve.card ≤ 3 * chosen.card →
        boundaryReserveFraction * (q : ℚ) ≤ chosen.card ∧
        ∀ u, ((G.boundaryCrossingAt (boundaryReassign assigned requirements)
            (univ.filter fun e => colour e ∈ chosen) u).card : ℚ) ≤
          3 * boundarySwitchWeight * chosen.card + (μ : ℚ) * boundaryRecordLimit := by
  let record := G.boundaryGraphRecord assigned heavy colour
  let retained := (univ.filter fun x => (record x).card ≤ boundaryRecordLimit) \ (marked ∪ leaf)
  have hcost := (G.boundaryGraphRecord_total assigned heavy colour).trans hheavy
  obtain ⟨half, hsize⟩ := boundary_records_after_trimming record marked leaf hμ hD hmark hleaf hcost
  let drop (A : Finset (V × L)) := (G.insideEdges (A.image Prod.fst)).image colour
  obtain ⟨A, hA, _, hreserveSize, hselect⟩ := prepare_boundary_record_colours hμ hD retained record
    half hsize drop (fun A hA => G.boundaryRecord_discard_cost colour A hA cap)
  let locked := A.image Prod.fst
  let reserve := recordSupport retained record A \ drop A
  have hsizeLocked : locked.card ≤ boundaryRecordLimit := card_image_le.trans hA
  have hkeep (x : Fin q) (hx : x ∈ reserve) : A ⊆ record x :=
    (mem_filter.mp (mem_sdiff.mp hx).1).2
  have hdrop (e : E) (he : e ∈ G.insideEdges locked) : colour e ∉ reserve := by
    intro hx
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨e, he, rfl⟩)
  have hqpos : 0 < q := by
    by_contra! hn
    have hzero : q = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_div] at hD
    exact (not_le_of_gt ((by norm_num : (0 : ℚ) < 720).trans boundaryDegreeRatio_gt_720)) hD
  have hnonempty : reserve.Nonempty := by
    apply card_pos.mp
    have hpos : (0 : ℚ) < 3 * boundaryReserveFraction * (q : ℚ) :=
      mul_pos (mul_pos (by norm_num) boundaryReserveFraction_pos) (by exact_mod_cast hqpos)
    exact_mod_cast hpos.trans_le hreserveSize
  have hlocked : locked ⊆ heavy := by
    intro u hu
    obtain ⟨x, hx⟩ := hnonempty
    obtain ⟨entry, hentry, hfst⟩ := mem_image.mp hu
    have hrecord : entry ∈ G.boundaryGraphRecord assigned heavy colour x := hkeep x hx hentry
    obtain ⟨v, hv, hf⟩ := mem_biUnion.mp hrecord
    obtain ⟨f, _, heq⟩ := mem_image.mp hf
    have he : v = u := (congrArg Prod.fst heq).trans hfst
    exact he ▸ hv
  refine ⟨A, reserve, hA, hlocked, hreserveSize, ?_, hdrop, ?_⟩
  · intro x hx
    have hret : x ∈ retained := (mem_filter.mp (mem_sdiff.mp hx).1).1
    have hex := (mem_sdiff.mp hret).2
    exact ⟨hkeep x hx, fun hm => hex (mem_union_left _ hm), fun hm => hex (mem_union_right _ hm)⟩
  intro chosen hsub hthird
  obtain ⟨hreserve, hunlocked⟩ := hselect chosen hsub hthird
  let copies := univ.filter fun e => colour e ∈ chosen
  have hl : 10001 * boundaryEdgeFraction * (q : ℚ) ≤ 3 * boundarySwitchWeight * chosen.card := by
    have hscaled := hreserve
    change boundaryReserveFraction * (q : ℚ) ≤ chosen.card at hscaled
    have hq : (0 : ℚ) ≤ boundaryReserveFraction * (q : ℚ) :=
      mul_nonneg boundaryReserveFraction_pos.le (Nat.cast_nonneg q)
    norm_num [boundaryEdgeFraction, boundarySwitchWeight]
    linarith only [hscaled, hq]
  refine ⟨hreserve, ?_⟩
  intro u
  by_cases hu : u ∈ locked
  · rw [G.boundaryRecord_locked_vertex_zero assigned heavy colour proper chosen A
      (fun x hx => hkeep x (hsub hx)) (fun e he hx => hdrop e he (hsub hx)) hu]
    simp only [card_empty, Nat.cast_zero]
    have hLambda : 0 ≤ boundarySwitchWeight := by norm_num [boundarySwitchWeight]
    positivity
  have initial : ((G.boundaryCrossingAt assigned copies u).card : ℚ) ≤
      3 * boundarySwitchWeight * chosen.card := by
    by_cases hU : u ∈ heavy
    · let X := {u} ×ˢ (univ : Finset L)
      have hX : Disjoint A X := by
        apply Finset.disjoint_left.mpr
        rintro ⟨v,ℓ⟩ hv huX
        have hvu : v = u := mem_singleton.mp (mem_product.mp huX).1
        subst v
        exact hu (mem_image.mpr ⟨(u,ℓ), hv, rfl⟩)
      have hsmallX : X.card ≤ 5 := by simpa [X, card_product] using smallLabels
      exact (by exact_mod_cast G.boundaryRecord_selected_degree assigned heavy colour proper chosen hU :
        ((G.boundaryCrossingAt assigned copies u).card : ℚ) ≤
          (chosen.filter fun x => ¬ Disjoint X (record x)).card).trans (hunlocked X hX hsmallX)
    · have hsub : G.boundaryCrossingAt assigned copies u ⊆ G.boundaryCrossingAt assigned univ u := by
        intro e he
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
      exact (by exact_mod_cast card_le_card hsub :
        ((G.boundaryCrossingAt assigned copies u).card : ℚ) ≤
          (G.boundaryCrossingAt assigned univ u).card).trans ((hlight u hU).trans hl)
  have increase := G.boundaryRecord_reassignment_bound assigned (boundaryReassign assigned A)
    copies locked (fun v hv => boundaryReassign_notMem assigned A hv) cap hu
  have increaseQ : ((G.boundaryCrossingAt (boundaryReassign assigned A) copies u).card : ℚ) ≤
      (G.boundaryCrossingAt assigned copies u).card + (μ : ℚ) * locked.card := by exact_mod_cast increase
  have hsizeQ : (locked.card : ℚ) ≤ boundaryRecordLimit := by exact_mod_cast hsizeLocked
  exact increaseQ.trans (add_le_add initial (mul_le_mul_of_nonneg_left hsizeQ (Nat.cast_nonneg μ)))

/-- A fixed partition into three pairing types is a special case of reserve
selection on the moved graph. -/
theorem boundaryGraph_select_low_crossing_degree [Fintype L] {q μ : ℕ}
    (hμ : 1 ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (assigned : V → L) (heavy : Finset V) (colour : E → Fin q)
    (proper : G.ProperColoring colour) (cap : G.maxMultiplicity ≤ μ) (smallLabels : Fintype.card L ≤ 5)
    (hheavy : ∑ u ∈ heavy, (G.boundaryCrossingAt assigned univ u).card ≤ 120000 * q)
    (hlight : ∀ u ∉ heavy, ((G.boundaryCrossingAt assigned univ u).card : ℚ) ≤
      10001 * boundaryEdgeFraction * (q : ℚ))
    (marked leaf : Finset (Fin q)) (hmark : marked.card ≤ 3)
    (hleaf : (leaf.card : ℚ) ≤ boundaryEdgeFraction * q) (pairing : Fin q → Fin 3) :
    ∃ (requirements : Finset (V × L)) (chosen : Finset (Fin q)) (p : Fin 3),
      requirements.card ≤ boundaryRecordLimit ∧ boundaryReserveFraction * (q : ℚ) ≤ chosen.card ∧
      (∀ x ∈ chosen, pairing x = p ∧ x ∉ marked ∧ x ∉ leaf) ∧
      ∀ u, ((G.boundaryCrossingAt (boundaryReassign assigned requirements)
          (univ.filter fun e => colour e ∈ chosen) u).card : ℚ) ≤
        3 * boundarySwitchWeight * chosen.card + (μ : ℚ) * boundaryRecordLimit := by
  obtain ⟨A, reserve, hA, _, _, hkeep, _, hchoose⟩ := G.boundaryGraph_prepare_low_crossing_degree
    hμ hD assigned heavy colour proper cap smallLabels hheavy hlight marked leaf hmark hleaf
  obtain ⟨p, hp⟩ := boundary_pairing_largest_class reserve pairing
  let chosen := reserve.filter fun x => pairing x = p
  obtain ⟨hρ, hdegree⟩ := hchoose chosen (filter_subset _ _) hp
  refine ⟨A, chosen, p, hA, hρ, ?_, hdegree⟩
  intro x hx
  obtain ⟨hr, hpair⟩ := mem_filter.mp hx
  exact ⟨hpair, (hkeep x hr).2⟩

end Stiebitz.Multigraph
