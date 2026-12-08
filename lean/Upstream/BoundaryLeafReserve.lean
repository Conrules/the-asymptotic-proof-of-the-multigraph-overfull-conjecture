import Upstream.BoundarySelectedPairs

/-! The distinguished leaf label in the nonambient boundary argument. Its
colours are excluded before locking the exceptional vertices. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E) {k q : ℕ} (labels : V → Option (Fin k)) (anchor : Fin k)

omit [DecidableEq V] [DecidableEq E] in
/-- All colours on edges from exceptional vertices to the leaf label. -/
noncomputable def boundaryLeafColours (colour : E → Fin q) : Finset (Fin q) :=
  (univ.filter (fun u => labels u = none)).biUnion fun u => (G.boundaryLinkCopies labels u anchor).image colour

omit [DecidableEq V] [DecidableEq E] in
theorem mem_boundaryLeafColours (colour : E → Fin q) {u : V} {e : E}
    (hu : labels u = none) (he : G.BoundaryLink labels u anchor e) :
    colour e ∈ G.boundaryLeafColours labels anchor colour :=
  mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩,
    mem_image.mpr ⟨e, (G.mem_boundaryLinkCopies labels).mpr he, rfl⟩⟩

omit [DecidableEq V] [DecidableEq E] in
/-- One leaf edge per exceptional vertex costs at most the number of such
vertices in the record palette. -/
theorem boundaryLeafColours_card_le (colour : E → Fin q)
    (leafCap : ∀ u, labels u = none → (G.boundaryLinkCopies labels u anchor).card ≤ 1) :
    (G.boundaryLeafColours labels anchor colour).card ≤ (univ.filter (fun u => labels u = none)).card := by
  unfold boundaryLeafColours
  refine card_biUnion_le.trans ?_
  simpa only [sum_const, smul_eq_mul, mul_one] using
    (sum_le_sum (fun u hu => card_image_le.trans (leafCap u (mem_filter.mp hu).2)) :
      (∑ u ∈ univ.filter (fun u => labels u = none), ((G.boundaryLinkCopies labels u anchor).image colour).card) ≤
        ∑ _u ∈ univ.filter (fun u => labels u = none), 1)

omit [Fintype V] [DecidableEq E] in
private theorem boundaryLinkWeight_le_one (hq : 0 < q) {u : V} (hu : G.degree u = q) (i : Fin k) :
    G.boundaryLinkWeight labels q u i ≤ 1 := by
  have hs : G.boundaryLinkCopies labels u i ⊆ G.incidentEdges u := by
    intro e he
    obtain ⟨v, _, hav⟩ := (G.mem_boundaryLinkCopies labels).mp he
    exact G.mem_incidentEdges.mpr (hav.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  have hb : (G.boundaryLinkCopies labels u i).card ≤ q := (card_le_card hs).trans_eq hu
  unfold boundaryLinkWeight
  apply (div_le_iff₀ (Nat.cast_pos.mpr hq : (0 : ℝ) < q)).mpr
  simpa only [one_mul] using (show ((G.boundaryLinkCopies labels u i).card : ℝ) ≤ q by exact_mod_cast hb)

omit [DecidableEq E] in
/-- The leaf label is isolated in the auxiliary switching graph. -/
theorem boundary_leaf_isolated (a : ℚ) (hq : 0 < q) (one : 1 ≤ (a : ℝ) * q)
    (full : ∀ u, labels u = none → G.degree u = q)
    (leafCap : ∀ u, labels u = none → (G.boundaryLinkCopies labels u anchor).card ≤ 1) (i : Fin k) :
    ¬ (G.boundarySwitchGraph labels (a : ℝ) q).Adj anchor i := by
  rw [G.boundarySwitchGraph_adj]
  rintro ⟨_, hadj⟩
  have one' : (1 : ℝ) / q ≤ a :=
    (div_le_iff₀ (Nat.cast_pos.mpr hq : (0 : ℝ) < q)).mpr one
  have hzero : (∑ u ∈ univ.filter (fun u => labels u = none),
      max (G.boundaryLinkWeight labels q u anchor * G.boundaryLinkWeight labels q u i - 100 * (a : ℝ)) 0) = 0 := by
    apply sum_eq_zero
    intro u hu
    have hp := (mem_filter.mp hu).2
    have hw : G.boundaryLinkWeight labels q u anchor ≤ (1 : ℝ) / q :=
      div_le_div_of_nonneg_right (by exact_mod_cast leafCap u hp) (Nat.cast_nonneg q)
    have hn : 0 ≤ G.boundaryLinkWeight labels q u anchor := by unfold boundaryLinkWeight; positivity
    have hprod := (mul_le_mul_of_nonneg_left (G.boundaryLinkWeight_le_one labels hq (full u hp) i) hn)
    simp only [mul_one] at hprod
    have ha : (0 : ℝ) ≤ a := (by positivity : (0 : ℝ) ≤ 1 / q).trans one'
    exact max_eq_right (by linarith only [hprod, hw, one', ha])
  rw [hzero] at hadj
  exact (not_lt_of_ge (by positivity : 0 ≤ 4 * (k : ℝ)^2)) hadj

omit [DecidableEq E] in
/-- The isolated leaf label forms its own combined component. -/
theorem boundary_leaf_component_eq_iff (a : ℚ) (hq : 0 < q) (one : 1 ≤ (a : ℝ) * q)
    (full : ∀ u, labels u = none → G.degree u = q)
    (leafCap : ∀ u, labels u = none → (G.boundaryLinkCopies labels u anchor).card ≤ 1) (i : Fin k) :
    G.boundaryComponent labels a q i = G.boundaryComponent labels a q anchor ↔ i = anchor := by
  constructor
  · intro h
    have hr := (G.boundaryComponent_eq_iff labels a q anchor i).mp h.symm
    obtain ⟨w⟩ := hr
    cases w with
    | nil => rfl
    | cons hadj _ => exact (G.boundary_leaf_isolated labels anchor a hq one full leafCap _ hadj).elim
  · rintro rfl
    rfl

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- A strongest assignment of an exceptional vertex cannot use the leaf
label when its link has at most one edge. -/
theorem boundary_main_ne_leaf (hq : 0 < q) (big : 2 * k < q) (main : V → Fin k)
    (mainLower : ∀ u, labels u = none → 1 / (2 * (k : ℝ)) ≤ G.boundaryLinkWeight labels q u (main u))
    (leafCap : ∀ u, labels u = none → (G.boundaryLinkCopies labels u anchor).card ≤ 1)
    {u : V} (hu : labels u = none) : main u ≠ anchor := by
  intro he
  have hk : 0 < k := Nat.zero_lt_of_lt (main u).isLt
  have h₁ : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have h₂ : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlt : (1 : ℝ) / q < 1 / (2 * (k : ℝ)) := by
    have hN : 2 * (k : ℝ) < q := by exact_mod_cast big
    exact (one_div_lt_one_div_of_lt h₁ hN)
  have h := mainLower u hu
  rw [he, boundaryLinkWeight] at h
  exact (not_lt_of_ge (h.trans (div_le_div_of_nonneg_right (by exact_mod_cast leafCap u hu) h₂.le))) hlt

omit [DecidableEq E] in
/-- No selected record can assign an exceptional vertex to the isolated
leaf component. The conclusion holds for the preselected pool. -/
theorem BoundarySelectedPairs.reassigned_ne_leaf (a : ℚ) (hq : 0 < q) (big : 2 * k < q)
    (one : 1 ≤ (a : ℝ) * q) (full : ∀ u, labels u = none → G.degree u = q)
    (leafCap : ∀ u, labels u = none → (G.boundaryLinkCopies labels u anchor).card ≤ 1)
    (main : V → Fin k)
    (mainLower : ∀ u, labels u = none → 1 / (2 * (k : ℝ)) ≤ G.boundaryLinkWeight labels q u (main u))
    (colour : E → Fin q) (marked leafColours : Finset (Fin q)) (target : Fin k → ℕ) (μ : ℕ)
    (excluded : G.boundaryLeafColours labels anchor colour ⊆ leafColours)
    (D : G.BoundarySelectedPairs labels (G.boundaryComponent labels a q) (G.boundaryAssignment labels a q main)
      (G.boundaryHeavyVertices labels a q main) colour marked leafColours target μ)
    {u : V} (hu : labels u = none) :
    boundaryReassign (G.boundaryAssignment labels a q main) D.requirements u ≠ G.boundaryComponent labels a q anchor := by
  let initial := G.boundaryAssignment labels a q main
  let leaf := G.boundaryComponent labels a q anchor
  let A := D.requirements
  have hinitial (v : V) (hv : labels v = none) : initial v ≠ leaf := by
    change G.boundaryAssignment labels a q main v ≠ G.boundaryComponent labels a q anchor
    rw [G.boundaryAssignment_of_exceptional labels a q main hv]
    intro he
    exact G.boundary_main_ne_leaf labels anchor hq big main mainLower leafCap hv
      ((G.boundary_leaf_component_eq_iff labels anchor a hq one full leafCap (main v)).mp he)
  by_cases locked : u ∈ A.image Prod.fst
  · intro heq
    have lower : (0 : ℚ) < 3 * boundaryReserveFraction * (q : ℚ) := by positivity [boundaryReserveFraction_pos]
    have hp : 0 < D.pool.card := by exact_mod_cast lower.trans_le D.pool_large
    obtain ⟨c, hc⟩ := card_pos.mp hp
    have hr := (D.pool_records c hc).1 (boundaryReassign_mem initial A locked)
    obtain ⟨v, _, hvr⟩ := mem_biUnion.mp hr
    obtain ⟨e, he, heq'⟩ := mem_image.mp hvr
    have hv : v = u := congrArg Prod.fst heq'
    subst v
    have hv' : initial (G.boundaryOppositeEndpoint u e) = leaf := (congrArg Prod.snd heq').trans heq
    have hlabel : labels (G.boundaryOppositeEndpoint u e) = some anchor := by
      cases h : labels (G.boundaryOppositeEndpoint u e) with
      | none => exact False.elim (hinitial _ h hv')
      | some i =>
        have hi := (G.boundaryAssignment_of_label labels a q main h).symm.trans hv'
        rw [(G.boundary_leaf_component_eq_iff labels anchor a hq one full leafCap i).mp hi]
    obtain ⟨_, hec⟩ := mem_filter.mp he
    have hinc := (mem_filter.mp (mem_filter.mp he).1).2.1
    have hlink : G.BoundaryLink labels u anchor e := by
      refine ⟨G.boundaryOppositeEndpoint u e, hlabel, ?_⟩
      unfold boundaryOppositeEndpoint
      by_cases h : G.tail e = u
      · exact Or.inl ⟨h, by simp [h]⟩
      · exact Or.inr ⟨by simp [h], hinc.resolve_left h⟩
    exact (D.pool_records c hc).2.2 (excluded (hec ▸ G.mem_boundaryLeafColours labels anchor colour hu hlink))
  · rw [boundaryReassign_notMem initial A locked]
    exact hinitial u hu

#audit_mathlib_axioms boundaryLeafColours_card_le
#audit_mathlib_axioms boundary_leaf_component_eq_iff
#audit_mathlib_axioms BoundarySelectedPairs.reassigned_ne_leaf

open Overfull ContractCircuit ColorCircuits BoundaryAugment
open private mem_bank from Overfull.FiveActual

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An unused coordinate rules out the exceptional system, which has a copy
between every pair of its five labels. -/
theorem boundary_no_exception_unused_label {P I : Type} (A : System (Fin 5) P I) (R : Finset I) (unused : Fin 5)
    (noHit : ∀ e ∈ R, (A.left e).1 ≠ unused ∧ (A.right e).1 ≠ unused) :
    ¬Nonempty (FiveActual.Exceptional A R) := by
  rintro ⟨X⟩
  have different : ∀ i : Fin 5, ∃ j : Fin 5, i ≠ j := by decide
  obtain ⟨j, hj⟩ := different unused
  have hpos : 0 < ((FiveActual.actual A R).bank unused j).card := by rw [X.single _ _ hj]; decide
  obtain ⟨e, he⟩ := card_pos.mp hpos
  obtain ⟨hr, _, hjoins⟩ := (mem_bank _ _ _ _ _).mp he
  exact hjoins.elim (fun h => (noHit e hr).1 h.1) (fun h => (noHit e hr).2 h.2)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Encoding at most four occupied labels into `Fin 5` cannot create an
exceptional system when the auxiliary terminals also obey the encoding. -/
theorem boundary_no_exception_of_fewer_labels {L T : Type} [Fintype L]
    (encoding : L ↪ Fin 5) (small : Fintype.card L < 5) (label : V → L)
    (pin : T → Bool → Fin 5) (hpin : ∀ t b, pin t b ∈ Set.range encoding)
    (R : Finset (AuxEdge E T q)) :
    ¬Nonempty (FiveActual.Exceptional (system (G.boundaryCircuitSystem (encoding ∘ label)) pin q) R) := by
  classical
  have hn : ¬ Function.Surjective encoding := by
    intro hs
    have hl := Fintype.card_le_of_surjective encoding hs
    rw [Fintype.card_fin] at hl
    omega
  change ¬ (∀ i, ∃ l, encoding l = i) at hn
  push Not at hn
  obtain ⟨unused, hnone⟩ := hn
  apply boundary_no_exception_unused_label _ R unused
  rintro (e | ⟨t, c⟩) _
  · exact ⟨hnone (label (G.tail e)), hnone (label (G.head e))⟩
  · obtain ⟨l, hl⟩ := hpin t false
    obtain ⟨r, hr⟩ := hpin t true
    exact ⟨fun h => hnone l (hl.trans h), fun h => hnone r (hr.trans h)⟩

omit [DecidableEq E] in
/-- On the encoded anchor, every real vertex lies in the original leaf
label once exceptional vertices have been kept out of that component. -/
theorem BoundarySelectedPairs.encoded_leaf_degree (a : ℚ) (main : V → Fin k)
    (colour : E → Fin q) (marked leaf : Finset (Fin q)) (target : Fin k → ℕ) (μ : ℕ)
    (D : G.BoundarySelectedPairs labels (G.boundaryComponent labels a q) (G.boundaryAssignment labels a q main)
      (G.boundaryHeavyVertices labels a q main) colour marked leaf target μ)
    (isolated : ∀ i, G.boundaryComponent labels a q i = G.boundaryComponent labels a q anchor → i = anchor)
    (avoids : ∀ u, labels u = none →
      boundaryReassign (G.boundaryAssignment labels a q main) D.requirements u ≠ G.boundaryComponent labels a q anchor)
    (degree : ∀ v, labels v = some anchor → G.degree v ≤ 1) (v : V)
    (hv : D.encoding (boundaryReassign (G.boundaryAssignment labels a q main) D.requirements v) =
      D.encoding (G.boundaryComponent labels a q anchor)) : G.degree v ≤ 1 := by
  have h := D.encoding.injective hv
  cases hl : labels v with
  | none => exact (avoids v hl h).elim
  | some i =>
    have hi := isolated i ((D.fixed_labels v i hl).symm.trans h)
    exact degree v (hi ▸ hl)

omit [Fintype V] [DecidableEq E] in
/-- A degree-one leaf label has no repeated real ports. A repeated
auxiliary port would give two copies on a single pair of labels. Either
property rules out the repeated port required by the exceptional system. -/
theorem boundary_no_exception_at_leaf {T : Type} (label : V → Fin 5) (pin : T → Bool → Fin 5)
    (leaf : Fin 5) (R : Finset (AuxEdge E T q))
    (hleaf : ∀ v, label v = leaf → G.degree v ≤ 1) (hpin : ∀ t, pin t false ≠ pin t true) :
    ¬Nonempty (FiveActual.Exceptional (system (G.boundaryCircuitSystem label) pin q) R) := by
  rintro ⟨X⟩
  let A := system (G.boundaryCircuitSystem label) pin q
  obtain ⟨p, e, f, he, hf, hne, hE, hF⟩ := X.same_port (X.order.symm leaf)
  have hE' : Hits A (leaf, p) e := by simpa only [Equiv.apply_symm_apply] using hE
  have hF' : Hits A (leaf, p) f := by simpa only [Equiv.apply_symm_apply] using hF
  clear hE hF
  rcases p with v | ⟨t, b⟩
  · have real (g : AuxEdge E T q) (hit : Hits A (leaf, Sum.inl v) g) :
        ∃ h : E, g = Sum.inl h ∧ label v = leaf ∧ G.Incides v h := by
      cases g with
      | inl h =>
        have hs : label (G.tail h) = leaf ∧ G.tail h = v ∨ label (G.head h) = leaf ∧ G.head h = v := by
          simpa [A, Hits, system, BoundaryAugment.place, boundaryCircuitSystem, Prod.ext_iff] using hit
        exact ⟨h, rfl, hs.elim (fun hx => hx.2 ▸ hx.1) (fun hx => hx.2 ▸ hx.1),
          hs.elim (fun hx => Or.inl hx.2) (fun hx => Or.inr hx.2)⟩
      | inr h => simp [A, Hits, system, Prod.ext_iff] at hit
    obtain ⟨e', rfl, hv, hie⟩ := real e hE'
    obtain ⟨f', rfl, _, hif⟩ := real f hF'
    have same := (card_le_one.mp (hleaf v hv)) e' (G.mem_incidentEdges.mpr hie) f' (G.mem_incidentEdges.mpr hif)
    exact hne (congrArg Sum.inl same)
  · have aux (g : AuxEdge E T q) (hit : Hits A (leaf, Sum.inr (t, b)) g) :
        ∃ c : Fin q, g = Sum.inr (t, c) := by
      rcases g with _ | ⟨u, c⟩
      · simp [A, Hits, system, BoundaryAugment.place, boundaryCircuitSystem, Prod.ext_iff] at hit
      · have hu : u = t := by
          simp [A, Hits, system, Prod.ext_iff] at hit
          exact hit.elim (fun h => h.2.1) (fun h => h.2.1)
        exact ⟨c, hu ▸ rfl⟩
    obtain ⟨i, rfl⟩ := aux e hE'
    obtain ⟨j, rfl⟩ := aux f hF'
    let B := (FiveActual.actual A R).bank (pin t false) (pin t true)
    have hB (c : Fin q) (hc : (Sum.inr (t, c) : AuxEdge E T q) ∈ R) :
        (Sum.inr (t, c) : AuxEdge E T q) ∈ B :=
      (mem_bank _ _ _ _ _).mpr ⟨hc, hpin t, Or.inl ⟨rfl, rfl⟩⟩
    have hc : B.card ≤ 1 := (X.single _ _ (hpin t)).le
    exact hne ((card_le_one.mp hc) _ (hB i he) _ (hB j hf))

#audit_mathlib_axioms boundary_no_exception_unused_label
#audit_mathlib_axioms boundary_no_exception_of_fewer_labels
#audit_mathlib_axioms boundary_no_exception_at_leaf

end Stiebitz.Multigraph
