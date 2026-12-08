import Upstream.BoundaryAssignedCutTransfer
import StiebitzOverfull.BoundaryScale

/-! The donor cut calculation before and after private endpoint detachment. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

section EndpointProjection

variable {V E K : Type} (G : Multigraph V E)

/-- Send a private endpoint back to the endpoint of the copy it replaced.
Unused private vertices do not occur in any edge. -/
def privatizedEndpointProjection (side : E → Option Bool) : V ⊕ E → V
  | .inl v => v
  | .inr e => if side e = some true then G.head e else G.tail e

@[simp] theorem privatizedEndpointProjection_tail (side : E → Option Bool) (e : E) :
    G.privatizedEndpointProjection side ((G.privatizeEnds side).tail e) = G.tail e := by
  rcases hs : side e with _ | b
  · simp [privatizeEnds, privatizedEndpointProjection, hs]
  · cases b <;> simp [privatizeEnds, privatizedEndpointProjection, hs]

@[simp] theorem privatizedEndpointProjection_head (side : E → Option Bool) (e : E) :
    G.privatizedEndpointProjection side ((G.privatizeEnds side).head e) = G.head e := by
  rcases hs : side e with _ | b
  · simp [privatizeEnds, privatizedEndpointProjection, hs]
  · cases b <;> simp [privatizeEnds, privatizedEndpointProjection, hs]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {k : ℕ} (labels : V → Option (Fin k)) (D : Finset E) (anchor : Fin k)

/-- In a label shore each selected detached endpoint charges only the edge
copies at its original endpoint. Thus the selected endpoint union never
has greater size or greater cut incidence after being projected back. -/
theorem boundaryDetach_assigned_positive_slack
    (hubs : ∀ e ∈ D, ∃ u i, labels u = none ∧ G.BoundaryLink labels u i e)
    (merge : Fin k → K) (assigned : V ⊕ E → K)
    (hfixed : ∀ w i, G.boundaryBalanceLabels labels D anchor w = some i → assigned w = merge i)
    (I : Finset K) (Y : Finset (V ⊕ E))
    (hY : Y ⊆ boundaryAssignedShore assigned I) (hcard : Y.card ≤ 3)
    (positive : let T := boundaryAssignedShore (assigned ∘ Sum.inl) I
      ∀ P ⊆ T, P.card ≤ 3 →
        0 < ((G.cutEdges T).card : ℤ) - 2 * ((G.betweenEdges P Tᶜ).card : ℤ)) :
    let H := G.privatizeEnds (G.boundaryDetachSide labels D)
    let S := boundaryAssignedShore assigned I
    0 < ((H.cutEdges S).card : ℤ) -
      2 * (((H.cutEdges S).filter (fun e => H.tail e ∈ Y ∨ H.head e ∈ Y)).card : ℤ) := by
  let side := G.boundaryDetachSide labels D
  let H := G.privatizeEnds side
  let S := boundaryAssignedShore assigned I
  let T := boundaryAssignedShore (assigned ∘ Sum.inl) I
  let project := G.privatizedEndpointProjection side
  let P := Y.image project ∩ T
  have ps : P ⊆ T := inter_subset_right
  have pcard : P.card ≤ 3 := (card_le_card inter_subset_left).trans (card_image_le.trans hcard)
  have tailAssigned (e : E) : assigned (H.tail e) = assigned (.inl (G.tail e)) := by
    obtain ⟨ht, _⟩ := G.boundaryDetach_endpoint_labels labels D anchor hubs e
    cases hl : labels (G.tail e) with
    | none => exact congrArg assigned (G.boundaryDetach_tail_eq_inl labels D hubs e hl)
    | some i =>
        exact (hfixed (H.tail e) i (ht.trans hl)).trans (hfixed (.inl (G.tail e)) i hl).symm
  have headAssigned (e : E) : assigned (H.head e) = assigned (.inl (G.head e)) := by
    obtain ⟨_, hh⟩ := G.boundaryDetach_endpoint_labels labels D anchor hubs e
    cases hl : labels (G.head e) with
    | none => exact congrArg assigned (G.boundaryDetach_head_eq_inl labels D hubs e hl)
    | some i =>
        exact (hfixed (H.head e) i (hh.trans hl)).trans (hfixed (.inl (G.head e)) i hl).symm
  have ht (e : E) : H.tail e ∈ S ↔ G.tail e ∈ T := by
    simp [S, T, boundaryAssignedShore, tailAssigned e]
  have hh (e : E) : H.head e ∈ S ↔ G.head e ∈ T := by
    simp [S, T, boundaryAssignedShore, headAssigned e]
  have same : H.cutEdges S = G.cutEdges T :=
    G.boundaryDetach_assigned_cutEdges labels D anchor hubs merge assigned hfixed I
  have hm : ((H.cutEdges S).filter (fun e => H.tail e ∈ Y ∨ H.head e ∈ Y)).card ≤
        (G.betweenEdges P Tᶜ).card := by
    apply card_le_card
    intro e he
    obtain ⟨hcut, hmark⟩ := mem_filter.mp he
    apply G.mem_betweenEdges.mpr
    rcases hmark with htail | hhead
    · have heT := (ht e).mp (hY htail)
      have out : G.head e ∉ T :=
        ((H.mem_cutEdges.mp hcut).resolve_right (fun h => h.1 (hY htail))).2 ∘ (hh e).mpr
      have hp : G.tail e ∈ P := mem_inter.mpr
        ⟨mem_image.mpr ⟨H.tail e, htail, G.privatizedEndpointProjection_tail side e⟩, heT⟩
      exact Or.inl ⟨hp, mem_compl.mpr out⟩
    · have heT := (hh e).mp (hY hhead)
      have out : G.tail e ∉ T :=
        ((H.mem_cutEdges.mp hcut).resolve_left (fun h => h.2 (hY hhead))).1 ∘ (ht e).mpr
      have hp : G.head e ∈ P := mem_inter.mpr
        ⟨mem_image.mpr ⟨H.head e, hhead, G.privatizedEndpointProjection_head side e⟩, heT⟩
      exact Or.inr ⟨mem_compl.mpr out, hp⟩
  have hpos : 0 < ((G.cutEdges T).card : ℤ) - 2 * ((G.betweenEdges P Tᶜ).card : ℤ) :=
    positive P ps pcard
  change 0 < ((H.cutEdges S).card : ℤ) - 2 * (((H.cutEdges S).filter
    (fun e => H.tail e ∈ Y ∨ H.head e ∈ Y)).card : ℤ)
  rw [← same] at hpos
  omega

end EndpointProjection

section Completion

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (F : Multigraph V E)

omit [DecidableEq E] in
theorem withPrivateLeaves_maxMultiplicity_le (q : ℕ) (O : Finset V) {μ : ℕ}
    (hμ : 1 ≤ μ) (hcap : F.maxMultiplicity ≤ μ) :
    (F.withPrivateLeaves q O).maxMultiplicity ≤ μ := by
  unfold withPrivateLeaves
  apply F.joinWithSlots_maxMultiplicity_le _ _ hcap
  · apply (maxMultiplicity_le_iff _ _).mpr
    intro u v
    simp [multiplicity, edgesBetween]
  · intro u w
    unfold privateLeafSlot
    split <;> omega

omit [Fintype V] [DecidableEq E] in
theorem onEdges_between_card_le (keep : Finset E) (P T : Finset V) :
    ((F.onEdges keep).betweenEdges P T).card ≤ (F.betweenEdges P T).card := by
  apply card_le_card_of_injOn Subtype.val
  · intro e he
    exact F.mem_betweenEdges.mpr ((F.onEdges keep).mem_betweenEdges.mp he)
  · exact Subtype.val_injective.injOn

/-- Every small exterior block has enough slack even when up to three of
its original endpoints account for all the marked incidences. -/
theorem privateLeafBoundary_exterior_positive_slack {q μ k : ℕ} (O : Finset V)
    (labels : V → Option (Fin k)) (hμ : 1 ≤ μ) (hd : F.maxDegree ≤ q)
    (hm : F.maxMultiplicity ≤ μ) (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    {X : Finset V} (hX : X ⊆ O)
    (hX₁ : ((q : ℚ) / μ) / 2 ≤ (X.card : ℚ)) (hX₂ : (X.card : ℚ) ≤ (q : ℚ) / μ + 19 / 20)
    (hwhole : ∀ u v i, labels u = some i → labels v = some i → (u ∈ X ↔ v ∈ X))
    (P : Finset (V ⊕ F.PrivateLeaves q O)) (hP : P ⊆ oldLift X (F.PrivateLeaves q O))
    (hPc : P.card ≤ 3) :
    let J := F.privateLeafBoundary q O labels
    let T := oldLift X (F.PrivateLeaves q O)
    0 < ((J.cutEdges T).card : ℤ) - 2 * ((J.betweenEdges P Tᶜ).card : ℤ) := by
  let K := F.withPrivateLeaves q O
  let lab : V ⊕ F.PrivateLeaves q O → Option (Fin k) := Sum.elim labels (fun _ => none)
  let J := K.boundaryGraph lab
  let T := oldLift X (F.PrivateLeaves q O)
  change 0 < ((J.cutEdges T).card : ℤ) - 2 * ((J.betweenEdges P Tᶜ).card : ℤ)
  have hwhole' (u v : V ⊕ F.PrivateLeaves q O) (i : Fin k) (hu : lab u = some i) (hv : lab v = some i) :
      u ∈ T ↔ v ∈ T := by
    cases u with
    | inr u => cases hu
    | inl u =>
        cases v with
        | inr v => cases hv
        | inl v => simpa only [T, mem_oldLift_inl] using hwhole u v i hu hv
  have hcut := (K.boundaryGraph_cut_identities lab T hwhole').1
  have hdg : ∀ v ∈ T, K.degree v = q := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
    exact F.withPrivateLeaves_degree_old O hd (hX hu)
  have hTc : T.card = X.card := card_map ..
  have h₁ : ((q : ℚ) / μ) / 2 ≤ (T.card : ℚ) := hTc ▸ hX₁
  have h₂ : (T.card : ℚ) ≤ (q : ℚ) / μ + 19 / 20 := hTc ▸ hX₂
  have hslack := K.ambient_cut_slack_gt_six_of_degree hμ (F.withPrivateLeaves_maxMultiplicity_le q O hμ hm)
    hD hdg hP hPc h₁ h₂
  have hbetween := K.onEdges_between_card_le (K.boundaryCopies lab) P Tᶜ
  rw [hcut]
  exact lt_of_le_of_lt (by decide : (0 : ℤ) ≤ 6)
    (lt_of_lt_of_le hslack (by exact sub_le_sub_left (Int.mul_le_mul_of_nonneg_left
      (by exact_mod_cast hbetween : ((J.betweenEdges P Tᶜ).card : ℤ) ≤ _) (by decide : (0 : ℤ) ≤ 2)) _))

end Completion

section Ambient

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (R : Multigraph V E) (copies : Finset E) {q : ℕ} (O : Finset V)

private theorem ambient_completed_cut_card_le (hr : R.Regular q)
    {X : Finset V} (hX : Xᶜ ⊆ O) :
    let F := R.onEdges copies
    let G := F.withPrivateLeaves q O
    (R.cutEdges X).card ≤ (G.cutEdges (oldLift Xᶜ (F.PrivateLeaves q O))ᶜ).card := by
  let F := R.onEdges copies
  let G := F.withPrivateLeaves q O
  have hd : F.maxDegree ≤ q := (F.maxDegree_le_iff q).mpr fun v =>
    (R.onEdges_degree_le copies v).trans_eq (hr v)
  have hOld := F.withPrivateLeaves_cut_eq_slack O hd Xᶜ hX
  have hR := hr.twice_inside_add_cut R Xᶜ
  have hmono : (F.insideEdges Xᶜ).card ≤ (R.insideEdges Xᶜ).card := by
    apply card_le_card_of_injOn Subtype.val
    · intro e he
      exact R.mem_insideEdges.mpr (F.mem_insideEdges.mp he)
    · exact Subtype.val_injective.injOn
  change (R.cutEdges X).card ≤ (G.cutEdges (oldLift Xᶜ (F.PrivateLeaves q O))ᶜ).card
  rw [R.cutEdges_compl] at hR
  rw [G.cutEdges_compl]
  unfold slack at hOld
  change ((G.cutEdges (oldLift Xᶜ (F.PrivateLeaves q O))).card : ℤ) =
    (q : ℤ) * ((Xᶜ.card : ℕ) : ℤ) - 2 * ((F.insideEdges Xᶜ).card : ℤ) at hOld
  zify at hmono hR ⊢
  exact le_of_eq_of_le (by omega : ((R.cutEdges X).card : ℤ) =
    (q : ℤ) * ((Xᶜ.card : ℕ) : ℤ) - 2 * ((R.insideEdges Xᶜ).card : ℤ)) (by omega)

omit [DecidableEq E] in
/-- Original endpoints of a marked ambient shore only use old ambient cut
copies. Copies marked at a deficit leaf cost at most one per marked vertex. -/
private theorem ambient_completed_marked_le {X : Finset V}
    (P : Finset (V ⊕ (R.onEdges copies).PrivateLeaves q O)) :
    let F := R.onEdges copies
    let G := F.withPrivateLeaves q O
    let P₀ := (univ : Finset V).filter (fun v => Sum.inl v ∈ P)
    ((G.betweenEdges P (oldLift Xᶜ (F.PrivateLeaves q O))).card) ≤
      (R.betweenEdges P₀ Xᶜ).card + P.card := by
  let F := R.onEdges copies
  let G := F.withPrivateLeaves q O
  let W := F.PrivateLeaves q O
  let T := oldLift Xᶜ W
  let P₀ := (univ : Finset V).filter (fun v => Sum.inl v ∈ P)
  dsimp only
  let z := F.privateLeafSlot q O
  let pred : CompletionEdge ↥copies Empty z → Prop := fun e =>
    (G.tail e ∈ P ∧ G.head e ∈ T) ∨ (G.tail e ∈ T ∧ G.head e ∈ P)
  change ((univ.filter pred).card) ≤ (R.betweenEdges P₀ Xᶜ).card + P.card
  have split_count : ((univ.filter pred).card) =
        ((univ : Finset ↥copies).filter (fun e => pred (.inl e))).card +
        ((univ : Finset Empty).filter (fun i => pred (.inr (.inl i)))).card +
        ((univ : Finset (CrossSlot z)).filter (fun s => pred (.inr (.inr s)))).card := by
    simp only [Finset.card_filter, Fintype.sum_sum_type]
    ac_rfl
  rw [split_count]
  have hEmpty : ((univ : Finset Empty).filter (fun i => pred (.inr (.inl i)))).card = 0 := by simp
  rw [hEmpty, add_zero]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn Subtype.val
    · intro e he
      apply R.mem_betweenEdges.mpr
      have h := (mem_filter.mp he).2
      change (Sum.inl (R.tail e.val) ∈ P ∧ Sum.inl (R.head e.val) ∈ T) ∨
        (Sum.inl (R.tail e.val) ∈ T ∧ Sum.inl (R.head e.val) ∈ P) at h
      simpa [T, P₀] using h
    · exact Subtype.val_injective.injOn
  · apply card_le_card_of_injOn (fun s : CrossSlot z => (Sum.inr s.2.1 : V ⊕ W))
    · intro s hs
      have h := (mem_filter.mp hs).2
      simp only [pred, G, withPrivateLeaves, joinWithSlots, T, oldLift,
        mem_map, Function.Embedding.inl_apply, Sum.inl_ne_inr, and_false, exists_false,
        false_or] at h
      exact h.2
    · intro s _ t _ h
      have hw : s.2.1 = t.2.1 := Sum.inr.inj h
      obtain ⟨u, w, a⟩ := s
      obtain ⟨v, x, b⟩ := t
      change w = x at hw
      subst x
      have ha := a.isLt
      have hb := b.isLt
      have hu : w.1 = u := by by_contra hh; simp [z, privateLeafSlot, hh] at ha
      have hv : w.1 = v := by by_contra hh; simp [z, privateLeafSlot, hh] at hb
      subst u
      subst v
      simp [z, privateLeafSlot] at ha hb
      have hAB : a = b := Fin.ext (by omega)
      rw [hAB]

/-- The small shore containing the ambient vertices retains positive
slack, after accounting for the deficit leaves among its marked endpoints. -/
theorem privateLeafBoundary_ambient_positive_slack {μ k : ℕ} (labels : V → Option (Fin k))
    (hμ : 1 ≤ μ) (hr : R.Regular q) (hm : R.maxMultiplicity ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ) {X : Finset V} (hX : Xᶜ ⊆ O)
    (hX₁ : ((q : ℚ) / μ) / 2 ≤ (X.card : ℚ)) (hX₂ : (X.card : ℚ) ≤ (q : ℚ) / μ + 19 / 20)
    (hwhole : ∀ u v i, labels u = some i → labels v = some i → (u ∈ X ↔ v ∈ X))
    (P : Finset (V ⊕ (R.onEdges copies).PrivateLeaves q O))
    (hP : P ⊆ (oldLift Xᶜ ((R.onEdges copies).PrivateLeaves q O))ᶜ) (hPc : P.card ≤ 3) :
    let F := R.onEdges copies
    let J := F.privateLeafBoundary q O labels
    let T := (oldLift Xᶜ (F.PrivateLeaves q O))ᶜ
    0 < ((J.cutEdges T).card : ℤ) - 2 * ((J.betweenEdges P Tᶜ).card : ℤ) := by
  let F := R.onEdges copies
  let K := F.withPrivateLeaves q O
  let lab : V ⊕ F.PrivateLeaves q O → Option (Fin k) := Sum.elim labels (fun _ => none)
  let J := K.boundaryGraph lab
  let T := (oldLift Xᶜ (F.PrivateLeaves q O))ᶜ
  let P₀ := (univ : Finset V).filter (fun v => Sum.inl v ∈ P)
  change 0 < ((J.cutEdges T).card : ℤ) - 2 * ((J.betweenEdges P Tᶜ).card : ℤ)
  have hwhole' (u v : V ⊕ F.PrivateLeaves q O) (i : Fin k) (hu : lab u = some i) (hv : lab v = some i) :
      u ∈ T ↔ v ∈ T := by
    cases u with
    | inr u => cases hu
    | inl u =>
        cases v with
        | inr v => cases hv
        | inl v => simpa [T] using hwhole u v i hu hv
  have hcut := (K.boundaryGraph_cut_identities lab T hwhole').1
  have hs : P₀ ⊆ X := by
    intro v hv
    simpa [T] using hP (mem_filter.mp hv).2
  have hp : P₀.card ≤ 3 := by
    refine (card_le_card_of_injOn (fun v : V => (Sum.inl v : V ⊕ F.PrivateLeaves q O)) ?_
      Sum.inl_injective.injOn).trans hPc
    intro v hv
    exact (mem_filter.mp hv).2
  have hbig := R.ambient_regular_cut_slack_gt_six hμ hr hm hD hs hp hX₁ hX₂
  have hmore : (R.cutEdges X).card ≤ (K.cutEdges T).card :=
    R.ambient_completed_cut_card_le copies O hr hX
  have hcount : (J.betweenEdges P Tᶜ).card ≤ (R.betweenEdges P₀ Xᶜ).card + P.card := by
    refine (K.onEdges_between_card_le (K.boundaryCopies lab) P Tᶜ).trans ?_
    simpa only [T, compl_compl] using R.ambient_completed_marked_le copies O (X := X) P
  rw [hcut]
  omega

/-- Strict donor slack on the actual detached edges of a small assigned
class, whether or not the shore contains the ambient label. -/
theorem boundaryFin_detached_ambient_positive_slack {μ k : ℕ} {K : Type}
    (labels : V → Option (Fin k)) (hOutside : ∀ v ∉ O, labels v = none)
    (hμ : 1 ≤ μ) (hr : R.Regular q) (hm : R.maxMultiplicity ≤ μ)
    (hD : boundaryDegreeRatio ≤ (q : ℚ) / μ)
    (D : Finset ↥(((R.onEdges copies).withPrivateLeaves q O).boundaryCopies
      (Sum.elim labels (fun _ => none))))
    (anchor : Fin (k + 1)) (merge : Fin (k + 1) → K)
    (assigned : (V ⊕ (R.onEdges copies).PrivateLeaves q O) ⊕
      ↥(((R.onEdges copies).withPrivateLeaves q O).boundaryCopies
        (Sum.elim labels (fun _ => none))) → K) (ℓ : K)
    (Y : Finset ((V ⊕ (R.onEdges copies).PrivateLeaves q O) ⊕
      ↥(((R.onEdges copies).withPrivateLeaves q O).boundaryCopies (Sum.elim labels (fun _ => none)))))
    (hY : ∀ v ∈ Y, assigned v = ℓ) (hYsize : Y.card ≤ 3) :
    let F := R.onEdges copies
    let X := (univ : Finset V).filter (fun v => assigned (.inl (.inl v)) = ℓ)
    let J := F.privateLeafBoundary q O labels
    let lab := F.boundaryFinLabel (q := q) O labels
    let H := J.privatizeEnds (J.boundaryDetachSide lab D)
    let det := J.boundaryBalanceLabels lab D anchor
    let S := univ.filter (fun v => assigned v = ℓ)
    let real := univ.filter (fun e => assigned (H.tail e) ≠ assigned (H.head e))
    let B := H.cutEdges S ∩ real
    ((q : ℚ) / μ) / 2 ≤ (X.card : ℚ) → (X.card : ℚ) ≤ (q : ℚ) / μ + 19 / 20 →
    (∀ e ∈ D, ∃ u i, lab u = none ∧ J.BoundaryLink lab u i e) →
    (∀ w i, det w = some i → assigned w = merge i) →
    0 < (B.card : ℤ) - 2 * ((B.filter (fun e => H.tail e ∈ Y ∨ H.head e ∈ Y)).card : ℤ) := by
  let F := R.onEdges copies
  let W := F.PrivateLeaves q O
  let X := (univ : Finset V).filter (fun v => assigned (.inl (.inl v)) = ℓ)
  let J := F.privateLeafBoundary q O labels
  let lab := F.boundaryFinLabel (q := q) O labels
  let H := J.privatizeEnds (J.boundaryDetachSide lab D)
  let det := J.boundaryBalanceLabels lab D anchor
  let S := (univ : Finset _).filter (fun v => assigned v = ℓ)
  let real := (univ : Finset _).filter (fun e => assigned (H.tail e) ≠ assigned (H.head e))
  let T := boundaryAssignedShore (assigned ∘ Sum.inl) {ℓ}
  dsimp only
  intro hlo hhi hubs hfixed
  change 0 < ((H.cutEdges S ∩ real).card : ℤ) -
    2 * (((H.cutEdges S ∩ real).filter (fun e => H.tail e ∈ Y ∨ H.head e ∈ Y)).card : ℤ)
  have hS : S = boundaryAssignedShore assigned {ℓ} := by
    ext v
    simp [S, boundaryAssignedShore]
  have subreal : H.cutEdges S ⊆ real := by
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun eq => ?_⟩
    rcases H.mem_cutEdges.mp he with h | h
    · exact h.2 (mem_filter.mpr ⟨mem_univ _, eq ▸ (mem_filter.mp h.1).2⟩)
    · exact h.1 (mem_filter.mpr ⟨mem_univ _, eq.symm ▸ (mem_filter.mp h.2).2⟩)
  rw [inter_eq_left.mpr subreal, hS]
  have oldFix (v : V ⊕ W) (i : Fin (k + 1)) (hv : lab v = some i) :
      assigned (.inl v) = merge i := hfixed (.inl v) i hv
  have oldOutside (v : V) (hv : v ∉ O) : assigned (.inl (.inl v)) = merge (Fin.last k) := by
    apply oldFix (.inl v)
    simp [lab, boundaryFinLabel, boundaryFullLabel, hv]
  have oldLeaf (w : W) : assigned (.inl (.inr w)) = merge (Fin.last k) := by
    apply oldFix (.inr w)
    rfl
  have hwhole (u v : V) (i : Fin k) (hu : labels u = some i) (hv : labels v = some i) :
      u ∈ X ↔ v ∈ X := by
    have ou : u ∈ O := Classical.not_not.mp fun h => Option.some_ne_none i (hu.symm.trans (hOutside u h))
    have ov : v ∈ O := Classical.not_not.mp fun h => Option.some_ne_none i (hv.symm.trans (hOutside v h))
    have hu' : lab (.inl u) = some i.castSucc := by simp [lab, boundaryFinLabel, boundaryFullLabel, ou, hu]
    have hv' : lab (.inl v) = some i.castSucc := by simp [lab, boundaryFinLabel, boundaryFullLabel, ov, hv]
    simp [X, oldFix _ _ hu', oldFix _ _ hv']
  have yS : Y ⊆ boundaryAssignedShore assigned {ℓ} := by
    intro v hv
    simp [boundaryAssignedShore, hY v hv]
  apply J.boundaryDetach_assigned_positive_slack lab D anchor hubs merge assigned hfixed {ℓ} Y yS hYsize
  dsimp only
  intro P hP hp
  change P ⊆ T at hP
  change 0 < ((J.cutEdges T).card : ℤ) - 2 * ((J.betweenEdges P Tᶜ).card : ℤ)
  by_cases hamb : merge (Fin.last k) = ℓ
  · have hX : Xᶜ ⊆ O := by
      intro v hv
      by_contra hout
      exact (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _, (oldOutside v hout).trans hamb⟩)
    have hT : T = (oldLift Xᶜ W)ᶜ := by
      ext v
      cases v with
      | inl v => simp [T, X, boundaryAssignedShore]
      | inr w => simp [T, boundaryAssignedShore, oldLeaf w, hamb, oldLift]
    rw [hT] at hP ⊢
    exact R.privateLeafBoundary_ambient_positive_slack copies O labels hμ hr hm hD hX hlo hhi hwhole P hP hp
  · have hX : X ⊆ O := by
      intro v hv
      by_contra hout
      exact hamb ((oldOutside v hout).symm.trans (mem_filter.mp hv).2)
    have hT : T = oldLift X W := by
      ext v
      cases v with
      | inl v => simp [T, X, boundaryAssignedShore]
      | inr w => simp [T, boundaryAssignedShore, oldLeaf w, hamb, oldLift]
    rw [hT] at hP ⊢
    have hd : F.maxDegree ≤ q := (F.maxDegree_le_iff q).mpr fun v => (R.onEdges_degree_le copies v).trans_eq (hr v)
    exact F.privateLeafBoundary_exterior_positive_slack O labels hμ hd
      ((R.onEdges_maxMultiplicity_le copies).trans hm) hD hX hlo hhi hwhole P hP hp

end Ambient

#audit_mathlib_axioms boundaryDetach_assigned_positive_slack
#audit_mathlib_axioms privateLeafBoundary_exterior_positive_slack
#audit_mathlib_axioms privateLeafBoundary_ambient_positive_slack
#audit_mathlib_axioms boundaryFin_detached_ambient_positive_slack

end Stiebitz.Multigraph
