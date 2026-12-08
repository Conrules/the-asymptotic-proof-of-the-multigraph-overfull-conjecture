import Upstream.BoundaryCircuitBridge
import StiebitzOverfull.BoundaryInitialParity
import Overfull.FiveClosePair
import Overfull.FiveCommonPair

/-! Select the reserved colours with a common pairing of the odd labels.
All real and auxiliary copies remain distinct in the resulting circuit lists. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz

open Overfull ContractCircuit BoundaryAugment

/-- An index for the auxiliary types, of which there are zero, one, or two. -/
def BoundaryPairKind : Option Bool → Type
  | none => Empty
  | some false => Unit
  | some true => Bool

instance boundaryPairKindFintype (r : Option Bool) : Fintype (BoundaryPairKind r) := by
  rcases r with _ | (_ | _) <;> dsimp [BoundaryPairKind] <;> infer_instance

/-- The positive side of the cut contributes an odd auxiliary degree
exactly when it contains an odd number of paired ends. -/
theorem boundary_splitTypes_card_mod {L T : Type} [Fintype T]
    {O : Finset L} (pair : T × Bool ≃ O) (side : L → Bool) :
    (splitTypes (fun t b => (pair (t, b)).val) side).card % 2 =
      (O.filter (fun l => side l = true)).card % 2 := by
  classical
  let bit (l : L) : ℕ := if side l then 1 else 0
  let hit (t : T) (b : Bool) := bit (pair (t, b)).val
  have hcount : (∑ t : T, (hit t true + hit t false)) =
      (O.filter (fun l => side l = true)).card := by
    have h := Equiv.sum_comp pair (fun l => bit l.val)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
    change (∑ t : T, (hit t true + hit t false)) = (∑ l : O, bit l.val) at h
    rw [h]
    change (∑ l ∈ O.attach, bit l.val) = _
    rw [sum_attach]
    unfold bit
    rw [← sum_filter]
    simp
  let cross (t : T) : ℕ := if side (pair (t, false)).val ≠ side (pair (t, true)).val then 1 else 0
  have hpoint (t : T) : cross t % 2 = (hit t true + hit t false) % 2 := by
    cases h : side (pair (t, false)).val <;> cases k : side (pair (t, true)).val <;> simp [cross, hit, bit, h, k]
  have hmod (S : Finset T) : (∑ t ∈ S, cross t) % 2 = (∑ t ∈ S, (hit t true + hit t false)) % 2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert t S ht ih =>
      rw [sum_insert ht, sum_insert ht, Nat.add_mod, Nat.add_mod (hit t true + hit t false), hpoint, ih]
  have hcross : (∑ t : T, cross t) = (splitTypes (fun t b => (pair (t, b)).val) side).card := by
    unfold cross splitTypes
    rw [← sum_filter]
    simp
  simpa only [hcross, hcount] using hmod univ

/-- An ordered chart of the four odd labels with prescribed first pair. -/
private theorem boundary_two_pair_chart {L : Type} [DecidableEq L] (O : Finset L) (size : O.card = 4)
    {x y : L} (hx : x ∈ O) (hy : y ∈ O) (hne : x ≠ y) :
    ∃ pair : Bool × Bool ≃ O, (pair (false, false)).val = x ∧ (pair (false, true)).val = y := by
  classical
  let rest := (O.erase x).erase y
  have hy' : y ∈ O.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
  have htwo : rest.card = 2 := by simp [rest, card_erase_of_mem hy', card_erase_of_mem hx, size]
  let other : Bool ≃ rest := Fintype.equivOfCardEq (by simp [htwo])
  let pair (position : Bool × Bool) : O := match position with
    | (false, false) => ⟨x, hx⟩
    | (false, true) => ⟨y, hy⟩
    | (true, b) => ⟨(other b).val, mem_of_mem_erase (mem_of_mem_erase (other b).property)⟩
  have hother (b : Bool) : (other b).val ≠ x ∧ (other b).val ≠ y :=
    ⟨(mem_erase.mp (mem_erase.mp (other b).property).2).1, (mem_erase.mp (other b).property).1⟩
  have hinj : Function.Injective pair := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have eq := congrArg Subtype.val h
    cases a <;> cases c
    · cases b <;> cases d <;> simp_all [pair]
    · cases b <;> simp [pair] at eq
      · exact ((hother d).1 eq.symm).elim
      · exact ((hother d).2 eq.symm).elim
    · cases d <;> simp [pair] at eq
      · exact ((hother b).1 eq).elim
      · exact ((hother b).2 eq).elim
    · exact Prod.ext rfl (other.injective (Subtype.ext eq))
  have hsurj : Function.Surjective pair := by
    intro v
    by_cases heq : v.val = x
    · exact ⟨(false, false), Subtype.ext heq.symm⟩
    by_cases hne' : v.val = y
    · exact ⟨(false, true), Subtype.ext hne'.symm⟩
    let w : rest := ⟨v.val, mem_erase.mpr ⟨hne', mem_erase.mpr ⟨heq, v.property⟩⟩⟩
    obtain ⟨b, hb⟩ := other.surjective w
    exact ⟨(true, b), Subtype.ext (congrArg (fun z : rest => z.val) hb)⟩
  exact ⟨Equiv.ofBijective pair ⟨hinj, hsurj⟩, rfl, rfl⟩

private theorem boundary_odd_degree_iff {P E : Type} (A : System (Fin 5) P E)
    (row : Finset E) (O : Finset (Fin 5)) (v : Fin 5)
    (hloop : ∀ e ∈ row, (A.left e).1 ≠ (A.right e).1)
    (hcut : ∀ side, (RepairClasses.cut A row.val side).card % 2 =
      (O.filter (fun l => side l = true)).card % 2) :
    Odd (row.filter (FiveActual.incident A v)).card ↔ v ∈ O := by
  classical
  have heq : RepairClasses.cut A row.val (atLabel v) = (row.filter (FiveActual.incident A v)).val := by
    change (row.filter (fun e => atLabel v (A.left e).1 ≠ atLabel v (A.right e).1)).val = _
    apply congrArg Finset.val
    apply filter_congr
    intro e he
    have hne := hloop e he
    by_cases hleft : (A.left e).1 = v <;> by_cases hright : (A.right e).1 = v
    · exact (hne (hleft.trans hright.symm)).elim
    all_goals simp [atLabel, FiveActual.incident, hleft, hright]
  have hpar := hcut (atLabel v)
  rw [heq] at hpar
  have hfilter : O.filter (fun l => atLabel v l = true) = if v ∈ O then {v} else ∅ := by
    ext l
    by_cases h : l = v <;> by_cases hv : v ∈ O <;> simp [atLabel, h, hv]
  change (row.filter (FiveActual.incident A v)).card % 2 = (O.filter _).card % 2 at hpar
  rw [hfilter] at hpar
  rw [Nat.odd_iff]
  by_cases hv : v ∈ O <;> simp_all

/-- Reserve at least a third of the candidate colours. They have one
common pairing, and each actual augmented colour has a compatible circuit
inventory in which distinct auxiliary types lie in distinct circuits. -/
theorem boundary_prepare_odd_pair_classes {P E : Type} {q : ℕ}
    (A : System (Fin 5) P E) (rows : Fin q → Finset E) (pool : Finset (Fin q))
    (O : Finset (Fin 5)) (heven : Even O.card)
    (hmatch : ∀ c ∈ pool, FiveActual.Matching A (rows c))
    (hloop : ∀ c ∈ pool, ∀ e ∈ rows c, (A.left e).1 ≠ (A.right e).1)
    (hcut : ∀ c ∈ pool, ∀ side, (RepairClasses.cut A (rows c).val side).card % 2 =
      (O.filter (fun l => side l = true)).card % 2) :
    ∃ (r : Option Bool) (pair : BoundaryPairKind r × Bool ≃ O) (retained : Finset (Fin q)),
      retained ⊆ pool ∧ pool.card ≤ 3 * retained.card ∧ ∀ c ∈ retained,
      let pin (t : BoundaryPairKind r) (b : Bool) := (pair (t, b)).val
      ∃ circuits : List (Circuit (system A pin q)),
        (circuits.map Circuit.edges).sum = (classEdges (T := BoundaryPairKind r) (rows c) c).val ∧
        ∀ C ∈ circuits, ∀ a b : BoundaryPairKind r,
          (Sum.inr (a, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges →
          (Sum.inr (b, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges → a = b := by
  classical
  have hcap : O.card ≤ 5 := (card_le_univ O).trans_eq (Fintype.card_fin 5)
  have hcases : O.card = 0 ∨ O.card = 2 ∨ O.card = 4 := by
    have hm := Nat.even_iff.mp heven
    omega
  have hregular {T : Type} [Fintype T] (pair : T × Bool ≃ O) {c : Fin q} (hc : c ∈ pool) :
      let pin (t : T) (b : Bool) := (pair (t, b)).val
      HasDecomposition (system A pin q) (classEdges (T := T) (rows c) c).val := by
    intro pin
    apply class_circuits A pin (by simp) _ _ (hmatch c hc) (hloop c hc)
    · intro t eq
      have bad := congrArg Prod.snd (pair.injective (Subtype.ext eq))
      cases bad
    · intro side
      exact (hcut c hc side).trans (boundary_splitTypes_card_mod pair side).symm
  rcases hcases with hzero | htwo | hfour
  · let pair : BoundaryPairKind none × Bool ≃ O :=
      Fintype.equivOfCardEq (by simp [BoundaryPairKind, hzero]; decide)
    refine ⟨none, pair, pool, Subset.rfl, by omega, ?_⟩
    intro c hc pin
    obtain ⟨circuits, h⟩ := hregular pair hc
    exact ⟨circuits, h, fun _ _ a => nomatch a⟩
  · let pair : BoundaryPairKind (some false) × Bool ≃ O :=
      Fintype.equivOfCardEq (by simp [BoundaryPairKind, htwo]; decide)
    refine ⟨some false, pair, pool, Subset.rfl, by omega, ?_⟩
    intro c hc pin
    obtain ⟨circuits, h⟩ := hregular pair hc
    exact ⟨circuits, h, fun _ _ a b _ _ => by cases a; cases b; rfl⟩
  · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < O.card)
    obtain ⟨y, hy, kept, hsub, hlarge, paths⟩ := FiveActual.common_partner A pool rows O x hx hfour hloop
      (fun c hc v => boundary_odd_degree_iff A (rows c) O v (hloop c hc) (hcut c hc))
    obtain ⟨hyx, hy⟩ := mem_erase.mp hy
    obtain ⟨pair, hlo, hhi⟩ := boundary_two_pair_chart O hfour hx hy hyx.symm
    refine ⟨some true, pair, kept, hsub, hlarge, ?_⟩
    intro c hc pin
    have hp := hsub hc
    obtain ⟨cs, heq, hsep⟩ := FiveActual.separate_types A (rows c) c pin O x y hx hy hyx.symm ⟨hlo, hhi⟩
      (fun t h => by have bad := congrArg Prod.snd (pair.injective (Subtype.ext h)); cases bad)
      (hmatch c hp) (hloop c hp)
      (fun side => (hcut c hp side).trans (boundary_splitTypes_card_mod pair side).symm) (paths c hc)
    refine ⟨cs, heq, ?_⟩
    intro C h a b ha hb
    change Bool at a b
    cases a <;> cases b
    · rfl
    · exact (hsep C h ⟨ha, hb⟩).elim
    · exact (hsep C h ⟨hb, ha⟩).elim
    · rfl

#audit_mathlib_axioms boundary_prepare_odd_pair_classes

/-- The parity of a sum of label weights counts just its odd summands. -/
theorem boundary_weight_sum_mod {L : Type} (S : Finset L) (weight : L → ℕ) :
    (∑ i ∈ S, weight i) % 2 = (S.filter (fun i => weight i % 2 = 1)).card % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hi' : i ∉ S.filter (fun j => weight j % 2 = 1) := fun h => hi (mem_of_mem_filter _ h)
    rw [sum_insert hi, Nat.add_mod, ih]
    by_cases h : weight i % 2 = 1
    · rw [filter_insert, if_pos h, card_insert_of_notMem hi']
      omega
    · rw [filter_insert, if_neg h]
      omega

/-- A cut of the encoded odd labels has the parity of the target weights on
the same shore of the original label set. -/
theorem boundary_encoded_odd_count_mod {L : Type} [Fintype L]
    (encoding : L ↪ Fin 5) (weight : L → ℕ) (side : Fin 5 → Bool) :
    let O := (univ.filter (fun l => weight l % 2 = 1)).map encoding
    (O.filter (fun l => side l = true)).card % 2 =
      (∑ l ∈ univ.filter (fun l => side (encoding l) = true), weight l) % 2 := by
  intro O
  let S := univ.filter (fun l => side (encoding l) = true)
  have hfilter : O.filter (fun j => side j = true) =
      (S.filter (fun l => weight l % 2 = 1)).map encoding := by
    ext j
    simp only [O, S, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, hs⟩
      exact ⟨l, ⟨hs, hl⟩, rfl⟩
    · rintro ⟨l, ⟨hs, hl⟩, rfl⟩
      exact ⟨⟨l, hl, rfl⟩, hs⟩
  rw [hfilter, card_map]
  exact (boundary_weight_sum_mod S weight).symm

/-- The chosen auxiliary types and the moved label targets prescribe the
same parity on every cut of the encoded label set. -/
theorem boundary_encoded_splitTypes_card_mod {L T : Type} [Fintype L] [Fintype T]
    (encoding : L ↪ Fin 5) (weight : L → ℕ)
    (pair : T × Bool ≃ (univ.filter (fun l => weight l % 2 = 1)).map encoding) (side : Fin 5 → Bool) :
    (splitTypes (fun t b => (pair (t, b)).val) side).card % 2 =
      (∑ l ∈ univ.filter (fun l => side (encoding l) = true), weight l) % 2 :=
  (boundary_splitTypes_card_mod pair side).trans (boundary_encoded_odd_count_mod encoding weight side)

/-- Encode at most five occupied labels by distinct elements of `Fin 5`. -/
noncomputable def boundary_five_label_embedding (L : Type) [Fintype L]
    (h : Fintype.card L ≤ 5) : L ↪ Fin 5 :=
  (Fintype.equivFin L).toEmbedding.trans (Fin.castLEEmb h)

namespace Multigraph

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [DecidableEq L] (G : Multigraph V E)

/-- The actual row of an already proper crossing-edge colour. -/
def boundaryColourRow {q : ℕ} (colour : E → Fin q) (copies : Finset E) (c : Fin q) : Finset E :=
  copies.filter fun e => colour e = c

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq L] in
/-- Properness on physical vertices supplies the matching of forbidden
ports after contracting the labels. -/
theorem boundaryColourRow_matching {q : ℕ} (colour : E → Fin q) (hc : G.ProperColoring colour)
    (copies : Finset E) (label : V → L) (c : Fin q) :
    FiveActual.Matching (G.boundaryCircuitSystem label) (boundaryColourRow colour copies c) := by
  intro p e he f hf hitE hitF
  have heq := ((mem_filter.mp he).2 : colour e = c).trans (mem_filter.mp hf).2.symm
  by_contra hne
  exact hc hne ⟨p.2, G.boundaryCircuit_hits_incides label p e hitE,
    G.boundaryCircuit_hits_incides label p f hitF⟩ heq

omit [DecidableEq L] in
/-- Contracting preserves the literal list of crossing copies on each cut. -/
theorem boundaryCircuit_cut_inventory (label : V → L) (copies : Finset E) (side : L → Bool) :
    RepairClasses.cut (G.boundaryCircuitSystem label) copies.val side =
      (G.cutEdges (univ.filter (fun v => side (label v) = true)) ∩ copies).val := by
  classical
  let shore := univ.filter (fun v => side (label v) = true)
  have heq : (copies.filter (fun e => side (label (G.tail e)) ≠ side (label (G.head e)))) =
      G.cutEdges shore ∩ copies := by
    ext e
    rw [mem_filter, mem_inter, G.mem_cutEdges]
    cases hleft : side (label (G.tail e)) <;> cases hright : side (label (G.head e)) <;> simp [shore, hleft, hright]
  change (copies.filter (fun e => side (label (G.tail e)) ≠ side (label (G.head e)))).val = _
  rw [heq]

/-- Prepare an exact family of reserved circuits using the actual coloured
crossing copies and the cut-parity class of each unmarked colour. -/
theorem boundary_prepare_odd_pair_rows {q : ℕ} (label : V → Fin 5)
    (colour : E → Fin q) (proper : G.ProperColoring colour) (copies : Finset E)
    (hcross : ∀ e ∈ copies, label (G.tail e) ≠ label (G.head e))
    (pool : Finset (Fin q)) (O : Finset (Fin 5)) (heven : Even O.card)
    (hcut : ∀ c ∈ pool, ∀ side : Fin 5 → Bool,
      ((G.cutEdges (univ.filter (fun v => side (label v) = true))) ∩ boundaryColourRow colour copies c).card % 2 =
        (O.filter (fun l => side l = true)).card % 2) :
    ∃ (r : Option Bool) (pair : BoundaryPairKind r × Bool ≃ O) (retained : Finset (Fin q)),
      retained ⊆ pool ∧ pool.card ≤ 3 * retained.card ∧ ∀ c ∈ retained,
      let pin (t : BoundaryPairKind r) (b : Bool) := (pair (t, b)).val
      ∃ circuits : List (Circuit (system (G.boundaryCircuitSystem label) pin q)),
        (circuits.map Circuit.edges).sum =
          (classEdges (T := BoundaryPairKind r) (boundaryColourRow colour copies c) c).val ∧
        ∀ C ∈ circuits, ∀ a b : BoundaryPairKind r,
          (Sum.inr (a, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges →
          (Sum.inr (b, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges → a = b := by
  apply boundary_prepare_odd_pair_classes _ _ pool O heven (fun c _ =>
    G.boundaryColourRow_matching colour proper copies label c)
  · intro c _ e he
    exact hcross e (mem_filter.mp he).1
  · intro c hc side
    rw [G.boundaryCircuit_cut_inventory]
    exact hcut c hc side

#audit_mathlib_axioms boundary_prepare_odd_pair_rows

variable [Fintype L]

/-- Encode the moved labels, giving unused values of `Fin 5` weight zero.
The pairing keeps every real edge and port fixed. -/
theorem boundary_prepare_encoded_rows {q : ℕ} (encoding : L ↪ Fin 5) (label : V → L)
    (row : Fin q → Finset E)
    (pool : Finset (Fin q)) (weight : L → ℕ) (heven : Even (∑ l, weight l))
    (hmatch : ∀ c ∈ pool, FiveActual.Matching (G.boundaryCircuitSystem (encoding ∘ label)) (row c))
    (hcross : ∀ c ∈ pool, ∀ e ∈ row c, label (G.tail e) ≠ label (G.head e))
    (hcut : ∀ c ∈ pool, ∀ S : Finset L,
      ((G.cutEdges (univ.filter (fun v => label v ∈ S))) ∩ row c).card % 2 =
        (∑ l ∈ S, weight l) % 2) :
    let O := (univ.filter (fun l => weight l % 2 = 1)).map encoding
    ∃ (r : Option Bool) (pair : BoundaryPairKind r × Bool ≃ O) (retained : Finset (Fin q)),
      retained ⊆ pool ∧ pool.card ≤ 3 * retained.card ∧ ∀ c ∈ retained,
      let pin (t : BoundaryPairKind r) (b : Bool) := (pair (t, b)).val
      ∃ circuits : List (Circuit (system (G.boundaryCircuitSystem (encoding ∘ label)) pin q)),
        (circuits.map Circuit.edges).sum = (classEdges (T := BoundaryPairKind r) (row c) c).val ∧
        ∀ C ∈ circuits, ∀ a b : BoundaryPairKind r,
          (Sum.inr (a, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges →
          (Sum.inr (b, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges → a = b := by
  classical
  intro O
  have hO : Even O.card := by
    rw [Nat.even_iff, show O.card = (univ.filter (fun l => weight l % 2 = 1)).card from card_map _]
    exact (boundary_weight_sum_mod univ weight).symm.trans (Nat.even_iff.mp heven)
  apply boundary_prepare_odd_pair_classes _ row pool O hO hmatch
    (fun c hc e he => encoding.injective.ne (hcross c hc e he))
  intro c hc side
  let S : Finset L := univ.filter (fun l => side (encoding l) = true)
  have hS : (univ.filter (fun v => side ((encoding ∘ label) v) = true)) = univ.filter (fun v => label v ∈ S) := by
    ext v
    simp [S]
  rw [G.boundaryCircuit_cut_inventory, hS]
  change (G.cutEdges (univ.filter (fun v => label v ∈ S)) ∩ row c).card % 2 = _
  exact (hcut c hc S).trans (boundary_encoded_odd_count_mod encoding weight side).symm

#audit_mathlib_axioms boundary_prepare_encoded_rows

/-- The exact retained circuit lists for a proper total colouring of the
detached boundary. -/
theorem boundary_prepare_encoded_pairs {q : ℕ} (encoding : L ↪ Fin 5) (label : V → L)
    (colour : E → Fin q) (proper : G.ProperColoring colour) (copies : Finset E)
    (hcross : ∀ e ∈ copies, label (G.tail e) ≠ label (G.head e))
    (pool : Finset (Fin q)) (weight : L → ℕ) (heven : Even (∑ l, weight l))
    (hcut : ∀ c ∈ pool, ∀ S : Finset L,
      ((G.cutEdges (univ.filter (fun v => label v ∈ S))) ∩ boundaryColourRow colour copies c).card % 2 =
        (∑ l ∈ S, weight l) % 2) :
    let O := (univ.filter (fun l => weight l % 2 = 1)).map encoding
    ∃ (r : Option Bool) (pair : BoundaryPairKind r × Bool ≃ O) (retained : Finset (Fin q)),
      retained ⊆ pool ∧ pool.card ≤ 3 * retained.card ∧ ∀ c ∈ retained,
      let pin (t : BoundaryPairKind r) (b : Bool) := (pair (t, b)).val
      ∃ circuits : List (Circuit (system (G.boundaryCircuitSystem (encoding ∘ label)) pin q)),
        (circuits.map Circuit.edges).sum =
          (classEdges (T := BoundaryPairKind r) (boundaryColourRow colour copies c) c).val ∧
        ∀ C ∈ circuits, ∀ a b : BoundaryPairKind r,
          (Sum.inr (a, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges →
          (Sum.inr (b, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges → a = b :=
  G.boundary_prepare_encoded_rows encoding label (boundaryColourRow colour copies) pool weight heven
    (fun c _ => G.boundaryColourRow_matching colour proper copies (encoding ∘ label) c)
    (fun _ _ e he => hcross e (mem_filter.mp he).1) hcut

#audit_mathlib_axioms boundary_prepare_encoded_pairs

/-- The copies of a partial colouring in a single colour that cross assigned
labels. The row is indexed by the original edge-copy type. -/
noncomputable def ColouringOn.boundaryPairRow {q : ℕ} {copies : Finset E}
    (C : G.ColouringOn copies q) (label : V → L) (c : Fin q) : Finset E :=
  (univ.filter (fun e : ↥copies => label (G.tail e) ≠ label (G.head e) ∧ C.colour e = c)).map
    (Function.Embedding.subtype (· ∈ copies))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype L] in
theorem ColouringOn.mem_boundaryPairRow {q : ℕ} {copies : Finset E} (C : G.ColouringOn copies q)
    (label : V → L) (c : Fin q) {e : E} :
    e ∈ C.boundaryPairRow G label c ↔
      label (G.tail e) ≠ label (G.head e) ∧ ∃ he : e ∈ copies, C.colour ⟨e, he⟩ = c := by
  rw [ColouringOn.boundaryPairRow, mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hf' := (mem_filter.mp hf).2
    exact ⟨hf'.1, f.property, hf'.2⟩
  · rintro ⟨he, hm, hc⟩
    exact ⟨⟨e, hm⟩, mem_filter.mpr ⟨mem_univ _, he, hc⟩, rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype L] in
theorem ColouringOn.boundaryPairRow_matching {q : ℕ} {copies : Finset E} (C : G.ColouringOn copies q)
    (label : V → L) (encoding : L ↪ Fin 5) (c : Fin q) :
    FiveActual.Matching (G.boundaryCircuitSystem (encoding ∘ label)) (C.boundaryPairRow G label c) := by
  intro p e he f hf hp hq
  obtain ⟨_, hem, hec⟩ := (C.mem_boundaryPairRow G label c).mp he
  obtain ⟨_, hfm, hfc⟩ := (C.mem_boundaryPairRow G label c).mp hf
  by_contra hne
  exact C.proper (e := ⟨e, hem⟩) (f := ⟨f, hfm⟩) (hne ∘ congrArg Subtype.val)
    ⟨p.2, G.boundaryCircuit_hits_incides (encoding ∘ label) p e hp,
      G.boundaryCircuit_hits_incides (encoding ∘ label) p f hq⟩ (hec.trans hfc.symm)

omit [Fintype L] in
theorem ColouringOn.boundaryPairRow_cut {q : ℕ} {copies : Finset E} (C : G.ColouringOn copies q)
    (label : V → L) (c : Fin q) (S : Finset L) :
    G.cutEdges (univ.filter (fun v => label v ∈ S)) ∩ C.boundaryPairRow G label c =
      C.crossingColourCopies (univ.filter (fun v => label v ∈ S)) c := by
  ext e
  rw [mem_inter, C.mem_boundaryPairRow G, C.mem_crossingColourCopies]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · rintro ⟨he, hcm⟩
    refine ⟨he, ?_, hcm⟩
    have h := G.mem_cutEdges.mp he
    rintro hl
    simp [hl] at h

/-- Prepare the retained lists directly from a proper partial colouring.
Internal copies never enter the lists. -/
theorem ColouringOn.boundary_prepare_encoded_pairs {q : ℕ} {copies : Finset E} (C : G.ColouringOn copies q)
    (encoding : L ↪ Fin 5) (label : V → L) (pool : Finset (Fin q)) (hpool : pool.Nonempty)
    (weight : L → ℕ)
    (hcut : ∀ c ∈ pool, ∀ S : Finset L,
      (C.crossingColourCopies (univ.filter (fun v => label v ∈ S)) c).card % 2 =
        (∑ l ∈ S, weight l) % 2) :
    let O := (univ.filter (fun l => weight l % 2 = 1)).map encoding
    ∃ (r : Option Bool) (pair : BoundaryPairKind r × Bool ≃ O) (retained : Finset (Fin q)),
      retained ⊆ pool ∧ pool.card ≤ 3 * retained.card ∧ ∀ c ∈ retained,
      let pin (t : BoundaryPairKind r) (b : Bool) := (pair (t, b)).val
      ∃ circuits : List (Circuit (system (G.boundaryCircuitSystem (encoding ∘ label)) pin q)),
        (circuits.map Circuit.edges).sum =
          (classEdges (T := BoundaryPairKind r) (C.boundaryPairRow G label c) c).val ∧
        ∀ D ∈ circuits, ∀ a b : BoundaryPairKind r,
          (Sum.inr (a, c) : AuxEdge E (BoundaryPairKind r) q) ∈ D.edges →
          (Sum.inr (b, c) : AuxEdge E (BoundaryPairKind r) q) ∈ D.edges → a = b := by
  have hcut' (c : Fin q) (hc : c ∈ pool) (S : Finset L) :
      (G.cutEdges (univ.filter (fun v => label v ∈ S)) ∩ C.boundaryPairRow G label c).card % 2 =
        (∑ l ∈ S, weight l) % 2 := by
    rw [C.boundaryPairRow_cut G label c S]
    exact hcut c hc S
  have heven : Even (∑ l, weight l) := by
    obtain ⟨c, hc⟩ := hpool
    have h := hcut' c hc univ
    have hwhole : G.cutEdges (univ : Finset V) = ∅ := by
      ext e
      simp [G.mem_cutEdges]
    have hshore : (univ.filter (fun v : V => label v ∈ (univ : Finset L))) = univ := by simp
    rw [hshore, hwhole, empty_inter, card_empty, Nat.zero_mod] at h
    exact Nat.even_iff.mpr h.symm
  apply G.boundary_prepare_encoded_rows encoding label (C.boundaryPairRow G label) pool weight heven
    (fun c _ => C.boundaryPairRow_matching G label encoding c)
    (fun c _ _ he => ((C.mem_boundaryPairRow G label c).mp he).1) hcut'

#audit_mathlib_axioms ColouringOn.boundary_prepare_encoded_pairs

end Multigraph

end Stiebitz
