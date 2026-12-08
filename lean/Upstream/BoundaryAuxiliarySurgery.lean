import Upstream.BoundaryAuxiliaryRecolour
import Upstream.BoundaryAmbientDonor
import Overfull.FiveSelectDonor

/-! Preserve the reserve circuits through the marked-colour repair and,
when an exception remains, absorb it with one actual donor. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

open Overfull ContractCircuit ColorCircuits BoundaryAugment FiveInventory
open private entry from Overfull.FourContract

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem boundaryAuxiliary_surgery
    (label : V → Fin 5) (r : Option Bool) (pin : BoundaryPairKind r → Bool → Fin 5)
    {q : ℕ} (real : Finset E) (colour : E → Fin q) (marked retained : Finset (Fin q))
    (cross : ∀ e ∈ real, label (G.tail e) ≠ label (G.head e))
    (split : ∀ t, pin t false ≠ pin t true)
    (separated : ∀ c ∈ retained, let A := system (G.boundaryCircuitSystem label) pin q
      ∃ cs : List (Circuit A),
      bag A cs = (classEdges (T := BoundaryPairKind r) (real.filter (fun e => colour e = c)) c).val ∧
      ∀ C ∈ cs, ∀ a b : BoundaryPairKind r,
        (Sum.inr (a, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges →
        (Sum.inr (b, c) : AuxEdge E (BoundaryPairKind r) q) ∈ C.edges → a = b)
    (rowGood : ∀ c ∉ marked, let A := system (G.boundaryCircuitSystem label) pin q
      HasDecomposition A (classEdges (T := BoundaryPairKind r) (real.filter (fun e => colour e = c)) c).val)
    (hmark : marked.card ≤ 3)
    (repairColours : Finset (Fin q)) (hrepair : repairColours.card ≤ 120)
    (repair : List (Circuit (system (G.boundaryCircuitSystem label) pin q)))
    (res : Finset (AuxEdge E (BoundaryPairKind r) q))
    (hRepairRows : bag (system (G.boundaryCircuitSystem label) pin q) repair + res.val =
      ∑ i ∈ marked ∪ repairColours,
        (classEdges (T := BoundaryPairKind r) (real.filter (fun e => colour e = i)) i).val)
    (hres : res = ∅ ∨ FiveActual.ExceptionalOn (system (G.boundaryCircuitSystem label) pin q) univ res)
    (d : ℕ)
    (degree : ∀ v, ((real.filter (fun e => colour e ∈ retained)).filter (G.Incides v)).card ≤ d)
    (spare : 20 * d + 123 < retained.card)
    (zero : IsEmpty (BoundaryPairKind r) →
      let A := system (G.boundaryCircuitSystem label) pin q
      ∀ cs : List (Circuit A),
      bag A cs + res.val = (boundaryAugmentedCopies (T := BoundaryPairKind r) real q).val →
      FiveActual.Exceptional A res →
      ∃ c ∈ cs, HasDecomposition A (res.val + c.edges)) :
    ∃ (selected lost : Finset (Fin q)) (cs : List (Circuit (system (G.boundaryCircuitSystem label) pin q))),
      marked ∪ retained ⊆ selected ∧ (selected \ retained).card ≤ 124 ∧ lost.card ≤ 124 ∧
      bag (system (G.boundaryCircuitSystem label) pin q) cs =
        ∑ i ∈ selected, (classEdges (T := BoundaryPairKind r) (real.filter (fun e => colour e = i)) i).val ∧
      ∀ c ∈ retained \ lost, ∀ a b : BoundaryPairKind r, a ≠ b →
      ∀ i : Fin cs.length, (Sum.inr (a, c) : AuxEdge E (BoundaryPairKind r) q) ∈ (cs.get i).edges →
      ∀ j : Fin q, (Sum.inr (b, j) : AuxEdge E (BoundaryPairKind r) q) ∉ (cs.get i).edges := by
  classical
  let T := BoundaryPairKind r
  let A := G.boundaryCircuitSystem label
  let B := system A pin q
  let M := marked ∪ repairColours
  let rowsOf (c : Fin q) := real.filter (fun e => colour e = c)
  let row (c : Fin q) := (classEdges (T := T) (rowsOf c) c).val
  let tag := boundaryAuxiliaryColour (T := T) colour
  have hM : M.card ≤ 123 := (card_union_le _ _).trans (by omega)
  have group (c : Fin q) : ∃ cs : List (Circuit B),
      (c ∉ M → bag B cs = row c) ∧
      (c ∈ retained → ∀ C ∈ cs, ∀ a b : T, (Sum.inr (a, c) : AuxEdge E T q) ∈ C.edges →
        (Sum.inr (b, c) : AuxEdge E T q) ∈ C.edges → a = b) := by
    by_cases hr : c ∈ retained
    · obtain ⟨cs, inventory, separate⟩ := separated c hr
      exact ⟨cs, fun _ => inventory, fun _ => separate⟩
    by_cases hm : c ∈ M
    · exact ⟨[], fun h => (h hm).elim, fun h => (hr h).elim⟩
    · obtain ⟨cs, hcs⟩ := rowGood c (fun h => hm (mem_union_left _ h))
      exact ⟨cs, fun _ => hcs, fun h => (hr h).elim⟩
  choose cs native apart using group
  have named (c : Fin q) (e : AuxEdge E T q) (he : e ∈ row c) : tag e = c := by
    change e ∈ classEdges (T := T) (rowsOf c) c at he
    rw [← boundaryAugmentedCopies_filter_colour real colour c] at he
    exact (mem_filter.mp he).2
  let all := repair ++ FiveInventory.rows B (univ \ M) cs
  have hAll : bag B all + res.val = (boundaryAugmentedCopies (T := T) real q).val := by
    have h := regroup B univ M (subset_univ _) row repair res cs hRepairRows
      (fun c hc => native c (mem_sdiff.mp hc).2)
    rw [boundaryAugmentedCopies_val, all_copies]
    exact h.trans (class_partition (T := T) real colour)
  have donor : res = ∅ ∨ ∃ C ∈ all, HasDecomposition B (res.val + C.edges) := by
    rcases hres with no | exception
    · exact Or.inl no
    right
    obtain ⟨X⟩ := boundary_exceptional_of_full_coordinates B res exception
    rcases isEmpty_or_nonempty T with empty | occupied
    · exact zero empty all hAll X
    let t : T := Classical.choice occupied
    let K := retained \ M
    have enough : 20 * d < K.card := by
      have h := card_le_card_sdiff_add_card (s := retained) (t := M)
      dsimp only [K]
      omega
    have pick (c : K) : ∃ C ∈ cs c.val, (Sum.inr (t, c.val) : AuxEdge E T q) ∈ C.edges := by
      have hbag := native c.val (mem_sdiff.mp c.property).2
      have h : (Sum.inr (t, c.val) : AuxEdge E T q) ∈ bag B (cs c.val) := by
        rw [hbag]
        exact (class_inr (rowsOf c.val) c.val c.val t).mpr rfl
      have nd : (bag B (cs c.val)).Nodup := hbag.symm ▸ (classEdges (T := T) (rowsOf c.val) c.val).nodup
      obtain ⟨i, hi, _⟩ := (owner B (cs c.val) nd _).mp h
      exact ⟨(cs c.val).get i, List.get_mem .., hi⟩
    choose candidates member uses using pick
    have hrow (c : K) (e : AuxEdge E T q) (he : e ∈ (candidates c).edges) : e ∈ row c.val := by
      rw [← native c.val (mem_sdiff.mp c.property).2]
      exact Multiset.mem_of_le (entry Circuit.edges _ (member c)) he
    have hname (e : AuxEdge E T q) (he : e ∈ res) : tag e ∈ M := by
      have h : e ∈ ∑ i ∈ M, row i := hRepairRows ▸ Multiset.mem_add.mpr (Or.inr he)
      change e ∈ ∑ i ∈ M, (classEdges (T := T) (realClass real colour i) i).val at h
      rw [sum_rows] at h
      exact (mem_filter.mp h).2
    let ink := (real.filter (fun e => colour e ∈ retained)).map
      (Function.Embedding.inl : E ↪ AuxEdge E T q)
    have inkCap (p : Port (Fin 5) (AuxPort V T)) : (ink.filter (Hits B p)).card ≤ d := by
      rcases p with ⟨l, v | v⟩
      · have sub : ink.filter (Hits B (l, Sum.inl v)) ⊆
          ((real.filter (fun e => colour e ∈ retained)).filter (G.Incides v)).map
            (Function.Embedding.inl : E ↪ AuxEdge E T q) := by
          intro e he
          obtain ⟨inInk, atPort⟩ := mem_filter.mp he
          change e ∈ (real.filter (fun f => colour f ∈ retained)).map
            (Function.Embedding.inl : E ↪ AuxEdge E T q) at inInk
          obtain ⟨f, hf, hfe⟩ := mem_map.mp inInk
          subst e
          have hit : Hits A (l, v) f := by simpa [B, system, Hits, place, Prod.ext_iff] using atPort
          exact mem_map.mpr ⟨f, mem_filter.mpr ⟨hf, G.boundaryCircuit_hits_incides label (l, v) f hit⟩, rfl⟩
        exact (card_le_card sub).trans (by simpa only [card_map] using degree v)
      · have eq : ink.filter (Hits B (l, Sum.inr v)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨inInk, atPort⟩ := mem_filter.mp he
          obtain ⟨e, _, rfl⟩ := mem_map.mp inInk
          simp [B, system, Hits, place] at atPort
        simp [eq]
    have crossAux (e : AuxEdge E T q) (he : e ∈ boundaryAugmentedCopies (T := T) real q) :
        (B.left e).1 ≠ (B.right e).1 := by
      cases e with
      | inl e => exact cross e ((mem_boundaryAugmentedCopies_inl real q e).mp he)
      | inr e => exact split e.1
    have crossR (e : AuxEdge E T q) (he : e ∈ res) : (B.left e).1 ≠ (B.right e).1 := by
      apply crossAux e
      change e ∈ (boundaryAugmentedCopies (T := T) real q).val
      rw [← hAll]
      exact Multiset.mem_add.mpr (Or.inr he)
    have crossC (c : K) (e : AuxEdge E T q) (he : e ∈ (candidates c).edges) :
        (B.left e).1 ≠ (B.right e).1 := by
      apply crossAux e
      have h := hrow c e he
      change e ∈ classEdges (T := T) (rowsOf c.val) c.val at h
      rw [← boundaryAugmentedCopies_filter_colour real colour c.val] at h
      exact (mem_filter.mp h).1
    have one (c : K) : ∃ aux : AuxEdge E T q, ∀ e ∈ (candidates c).edges, e ∉ ink → e = aux := by
      refine ⟨.inr (t, c.val), ?_⟩
      intro e he nonreal
      cases e with
      | inl e =>
        have hreal := (class_inl (rowsOf c.val) c.val e).mp (hrow c (.inl e) he)
        have he' := mem_filter.mp hreal
        exact (nonreal (mem_map.mpr ⟨e, mem_filter.mpr ⟨he'.1, he'.2.symm ▸ (mem_sdiff.mp c.property).1⟩, rfl⟩)).elim
      | inr e =>
        obtain ⟨u, i⟩ := e
        obtain rfl := (class_inr (rowsOf c.val) c.val i u).mp (hrow c (.inr (u, i)) he)
        rw [apart c.val (mem_sdiff.mp c.property).1 (candidates c) (member c) u t he (uses c)]
    have disjoint (c : K) : Disjoint res.val (candidates c).edges := by
      apply Multiset.disjoint_left.mpr
      intro e he hf
      exact (mem_sdiff.mp c.property).2 (named c.val e (hrow c e hf) ▸ hname e he)
    have idx (a b : K) (e : AuxEdge E T q) (ha : e ∈ (candidates a).edges)
        (hb : e ∈ (candidates b).edges) : a = b :=
      Subtype.ext ((named a.val e (hrow a e ha)).symm.trans (named b.val e (hrow b e hb)))
    obtain ⟨c, hc⟩ := X.clean_donor ink candidates idx disjoint crossR crossC one d inkCap
      (by simpa only [Fintype.card_coe] using enough)
    refine ⟨candidates c, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c.val, ?_, member c⟩), hc⟩
    exact mem_toList.mpr (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp c.property).2⟩)
  obtain ⟨Q, additional, final, incl, beyond, extra, inventory, survived⟩ :=
    selected_surgery B M retained row tag repair res cs hRepairRows native named donor
  have hQ : (Q \ retained).card ≤ 124 := by
    have hsub : Q \ retained ⊆ (Q \ (M ∪ retained)) ∪ M := by
      intro i hi
      obtain ⟨hQ, hret⟩ := mem_sdiff.mp hi
      by_cases hM : i ∈ M
      · exact mem_union_right _ hM
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hQ, by simp [hM, hret]⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hLost : (M ∪ additional).card ≤ 124 := (card_union_le _ _).trans (by omega)
  have hInc : marked ∪ retained ⊆ Q := (union_subset_union_left (subset_union_left : marked ⊆ M)).trans incl
  refine ⟨Q, M ∪ additional, final, hInc, hQ, hLost, inventory, ?_⟩
  have hrows : bag B final = ∑ i ∈ Q, (classEdges (T := T) (realClass real colour i) i).val := inventory
  have own := (final_owners A pin real colour Q final hrows).1
  intro c hc a b ne
  exact intact_final A pin c a b ne (rowsOf c) (cs c) final
    (native c (fun h => (mem_sdiff.mp hc).2 (mem_union_left _ h))) (apart c (mem_sdiff.mp hc).1)
    (fun C hC => survived c hc C hC) own

#audit_mathlib_axioms boundaryAuxiliary_surgery

end Stiebitz.Multigraph
