import Upstream.BoundaryCircuitBridge
import Overfull.FiveCircuitInventory
import Overfull.FiveCleanDonor

/-! The two ways of absorbing the exceptional five-label remainder in the
ambient boundary lemma, on actual multigraph edge copies. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.Multigraph

open Overfull ContractCircuit
open private incident_card from Overfull.FiveDonor
open private entry from Overfull.FourContract
open private at_coordinate from Overfull.FiveLabelDecomposition

variable {V E : Type} (G : Multigraph V E)

/-- An exceptional system presented using coordinates on its full label set
is exceptional in the original five labels. -/
theorem boundary_exceptional_of_full_coordinates
    (A : System FiveCorners.L V E) (res : Finset E)
    (h : FiveActual.ExceptionalOn A univ res) : Nonempty (FiveActual.Exceptional A res) := by
  classical
  obtain ⟨order, ⟨X⟩⟩ := h
  let incl : (univ : Finset FiveCorners.L) ≃ FiveCorners.L :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun l => ⟨⟨l, mem_univ _⟩, rfl⟩⟩
  let f := incl.symm.trans order.symm
  have hcoord : FiveActual.coordinate order = f := by
    funext l
    apply order.injective
    apply incl.injective
    change (order (FiveActual.coordinate order l)).val = incl (order (f l))
    rw [show incl (order (f l)) = l by simp [f]]
    exact at_coordinate order l (mem_univ _)
  rw [hcoord] at X
  let B := FourContract.rename f A
  have bank (v u : FiveCorners.L) :
      (FiveActual.actual A res).bank v u = (FiveActual.actual B res).bank (f v) (f u) := by
    unfold FiveActual.actual
    apply Finset.filter_congr
    intro e _
    simp only [FiveActual.joins, B,
      FourContract.rename, FourContract.movePort, Equiv.apply_eq_iff_eq, ne_eq]
  have part (v : FiveCorners.L) (e : E) : FiveActual.partAt A v e = FiveActual.partAt B (f v) e := by
    simp [FiveActual.partAt, B, FourContract.rename, FourContract.movePort]
  let original := X.order.trans f.symm
  have mapped (v : FiveCorners.L) : f (original v) = X.order v := f.apply_symm_apply _
  refine ⟨⟨original, fun v u n => (congrArg Finset.card (bank v u)).trans
    (X.single (f v) (f u) (fun h => n (f.injective h))), X.colorOfPart, ?_, ?_⟩⟩
  · intro v i e he hit
    rw [part]
    simp only [mapped]
    apply X.refines v i e _ hit
    rwa [bank, mapped, mapped] at he
  · intro v
    obtain ⟨b, p, hp⟩ := X.paired v
    refine ⟨b, p, fun i e he hit eq => ?_⟩
    rw [part, mapped]
    apply hp i e _ hit eq
    rwa [bank, mapped, mapped] at he

private theorem boundary_singleton_slack (label : V → FiveCorners.L) (B : Multiset E)
    (ℓ : FiveCorners.L) (mark : E → Bool)
    (cross : ∀ e ∈ B, label (G.tail e) ≠ label (G.head e)) :
    slack (G.boundaryCircuitSystem label) B (atLabel ℓ) mark =
      ((B.filter (FiveActual.incident (G.boundaryCircuitSystem label) ℓ)).card : ℤ) -
      2 * ((B.filter (fun e => FiveActual.incident (G.boundaryCircuitSystem label) ℓ e ∧
        mark e = true)).card : ℤ) := by
  induction B using Multiset.induction_on with
  | empty => simp [slack]
  | cons e B ih =>
    have he := cross e (Multiset.mem_cons_self _ _)
    have hB := ih fun e he => cross e (Multiset.mem_cons_of_mem he)
    rw [show slack (G.boundaryCircuitSystem label) (e ::ₘ B) (atLabel ℓ) mark =
      score (atLabel ℓ (label (G.tail e))) (atLabel ℓ (label (G.head e))) (mark e) +
        slack (G.boundaryCircuitSystem label) B (atLabel ℓ) mark by simp [slack, boundaryCircuitSystem], hB]
    rw [Multiset.filter_cons, Multiset.filter_cons]
    by_cases ht : label (G.tail e) = ℓ <;> by_cases hh : label (G.head e) = ℓ
    · exact (he (ht.trans hh.symm)).elim
    all_goals cases mark e <;>
      simp [atLabel, ht, hh, FiveActual.incident, boundaryCircuitSystem, score] <;> omega

/-- In the zero-auxiliary case a positive-slack label identifies an individual
donor circuit in the original list. -/
theorem boundaryCircuit_donor_zeroAux [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (label : V → FiveCorners.L) (copies residual : Finset E)
    (cs : List (Circuit (G.boundaryCircuitSystem label)))
    (hbag : FiveInventory.bag (G.boundaryCircuitSystem label) cs + residual.val = copies.val)
    (X : FiveActual.Exceptional (G.boundaryCircuitSystem label) residual)
    (cross : ∀ e ∈ copies, label (G.tail e) ≠ label (G.head e))
    (ℓ : FiveCorners.L) (Y : Finset V)
    (marks : ∀ e ∈ residual, ∀ v, label v = ℓ → G.Incides v e → v ∈ Y)
    (positive : let T := univ.filter (fun v => label v = ℓ)
      let B := G.cutEdges T ∩ copies
      0 < (B.card : ℤ) - 2 * (B.filter (fun e => G.tail e ∈ Y ∨ G.head e ∈ Y)).card) :
    ∃ c ∈ cs, HasDecomposition (G.boundaryCircuitSystem label) (residual.val + c.edges) := by
  let A := G.boundaryCircuitSystem label
  let mark : E → Bool := fun e => decide (G.tail e ∈ Y ∨ G.head e ∈ Y)
  let val (B : Multiset E) := slack A B (atLabel ℓ) mark
  have val_add (P Q : Multiset E) : val (P + Q) = val P + val Q := by simp [val, slack]
  have hpos : 0 < val copies.val := by
    unfold val A
    rw [G.boundaryCircuit_slack]
    simpa [atLabel, mark] using positive
  have subR : ∀ e ∈ residual, e ∈ copies := by
    intro e he
    change e ∈ copies.val
    rw [← hbag]
    exact Multiset.mem_add.mpr (Or.inr he)
  have subC : ∀ c ∈ cs, ∀ e ∈ c.edges, e ∈ copies := by
    intro c hc e he
    have hthere : e ∈ FiveInventory.bag A cs := Multiset.mem_of_le (entry Circuit.edges cs hc) he
    change e ∈ copies.val
    rw [← hbag]
    exact Multiset.mem_add.mpr (Or.inl hthere)
  have residual_val : val residual.val ≤ 0 := by
    have hcross : ∀ e ∈ residual.val, label (G.tail e) ≠ label (G.head e) :=
      fun e he => cross e (subR e he)
    change slack A residual.val (atLabel ℓ) mark ≤ 0
    rw [G.boundary_singleton_slack label residual.val ℓ mark hcross]
    have s : (residual.val.filter (FiveActual.incident A ℓ)) =
        residual.val.filter (fun e => FiveActual.incident A ℓ e ∧ mark e = true) := by
      apply Multiset.filter_congr
      intro e he
      refine ⟨fun inc => ⟨inc, ?_⟩, And.left⟩
      change label (G.tail e) = ℓ ∨ label (G.head e) = ℓ at inc
      apply decide_eq_true
      exact inc.imp (fun h => marks e he _ h (Or.inl rfl)) (fun h => marks e he _ h (Or.inr rfl))
    simp only [A] at s
    rw [← s]
    refine sub_nonpos.mpr ?_
    exact le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide)
  have donor : ∃ c ∈ cs, ℓ ∈ FiveActual.visited A c ∧ FiveActual.Fresh A residual c ℓ := by
    by_contra! none
    have circuit_val (c : Circuit A) (hc : c ∈ cs) : val c.edges ≤ 0 := by
      have hcros : ∀ e ∈ c.edges, (A.left e).1 ≠ (A.right e).1 := fun e he => cross e (subC c hc e he)
      change slack A c.edges (atLabel ℓ) mark ≤ 0
      rw [G.boundary_singleton_slack label c.edges ℓ mark hcros]
      by_cases hvis : ℓ ∈ FiveActual.visited A c
      · have htwo := FiveActual.two_incidences A c hcros ℓ hvis
        rw [htwo]
        have hf := none c hc hvis
        unfold FiveActual.Fresh at hf
        push Not at hf
        obtain ⟨p, hport, e, he, hp, f, hf, hfport⟩ := hf
        have hpℓ : label p.2 = ℓ := by
          rcases hp with eq | eq
          · have hlabel : label (G.tail e) = p.1 := congrArg Prod.fst eq
            have hv : G.tail e = p.2 := congrArg Prod.snd eq
            rw [← hv, hlabel, hport]
          · have hlabel : label (G.head e) = p.1 := congrArg Prod.fst eq
            have hv : G.head e = p.2 := congrArg Prod.snd eq
            rw [← hv, hlabel, hport]
        have hpY := marks f hf p.2 hpℓ (G.boundaryCircuit_hits_incides label p f hfport)
        have hmark : mark e = true := by
          have hinc := G.boundaryCircuit_hits_incides label p e hp
          apply decide_eq_true
          rcases hinc with ht | hh
          · exact Or.inl (ht.symm ▸ hpY)
          · exact Or.inr (hh.symm ▸ hpY)
        have hpos : 0 < (c.edges.filter (fun e => FiveActual.incident A ℓ e ∧ mark e = true)).card := by
          apply Multiset.card_pos_iff_exists_mem.mpr
          exact ⟨e, Multiset.mem_filter.mpr ⟨he, hp.imp (fun h => (congrArg Prod.fst h).trans hport)
            (fun h => (congrArg Prod.fst h).trans hport), hmark⟩⟩
        have hpos' : (1 : ℤ) ≤ ((c.edges.filter
            (fun e => FiveActual.incident A ℓ e ∧ mark e = true)).card : ℤ) := by exact_mod_cast hpos
        change (2 : ℤ) - 2 * ((c.edges.filter
          (fun e => FiveActual.incident A ℓ e ∧ mark e = true)).card : ℤ) ≤ 0
        linarith only [hpos']
      · have hz : (c.edges.filter (FiveActual.incident A ℓ)).card = 0 := by
          rw [incident_card A _ hcros, FiveActual.circuit_incidences,
            Multiset.count_eq_zero_of_notMem hvis, mul_zero]
        simp only [A] at hz
        rw [hz]
        omega
    have all (ls : List (Circuit A)) (hh : ∀ c ∈ ls, val c.edges ≤ 0) :
        val (FiveInventory.bag A ls) ≤ 0 := by
      induction ls with
      | nil => simp [val, slack, FiveInventory.bag]
      | cons c ls ih =>
        change val (c.edges + FiveInventory.bag A ls) ≤ 0
        rw [val_add]
        exact add_nonpos (hh c (List.mem_cons_self)) (ih fun d hd => hh d (List.mem_cons_of_mem _ hd))
    have hnonpos := add_nonpos (all cs circuit_val) residual_val
    rw [← val_add, hbag] at hnonpos
    exact (not_le_of_gt hpos) hnonpos
  obtain ⟨c, hc, hvis, hclear⟩ := donor
  have exc_disjoint : Disjoint residual.val c.edges := by
    have nd := copies.nodup
    rw [← hbag] at nd
    have dis := (Multiset.nodup_add.mp nd).2.2
    apply Multiset.disjoint_left.mpr
    intro e hr he
    have hthere : e ∈ FiveInventory.bag A cs := Multiset.mem_of_le (entry Circuit.edges cs hc) he
    exact Multiset.disjoint_left.mp dis hthere hr
  have hdonor := X.absorb c exc_disjoint
    (fun e he => (Multiset.mem_add.mp he).elim (fun hr => cross e (subR e hr))
      (fun hc' => cross e (subC c hc e hc')))
    (Or.inr ⟨ℓ, hvis, hclear⟩)
  exact ⟨c, hc, hdonor⟩

/-- Absorbing the zero-type donor gives a full decomposition on the same copies. -/
theorem boundaryCircuit_absorb_zeroAux [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (label : V → FiveCorners.L) (copies residual : Finset E)
    (cs : List (Circuit (G.boundaryCircuitSystem label)))
    (hbag : FiveInventory.bag (G.boundaryCircuitSystem label) cs + residual.val = copies.val)
    (X : FiveActual.Exceptional (G.boundaryCircuitSystem label) residual)
    (cross : ∀ e ∈ copies, label (G.tail e) ≠ label (G.head e))
    (ℓ : FiveCorners.L) (Y : Finset V)
    (marks : ∀ e ∈ residual, ∀ v, label v = ℓ → G.Incides v e → v ∈ Y)
    (positive : let T := univ.filter (fun v => label v = ℓ)
      let B := G.cutEdges T ∩ copies
      0 < (B.card : ℤ) - 2 * (B.filter (fun e => G.tail e ∈ Y ∨ G.head e ∈ Y)).card) :
    HasDecomposition (G.boundaryCircuitSystem label) copies.val := by
  obtain ⟨c, hc, hdonor⟩ := G.boundaryCircuit_donor_zeroAux label copies residual cs hbag X cross ℓ Y marks positive
  obtain ⟨result, hresult, _⟩ := FiveInventory.replace_one (G.boundaryCircuitSystem label) cs c hc residual hdonor
  exact ⟨result, hresult.trans hbag⟩

/-- The positive-auxiliary case of the ambient absorption. An edge-disjoint
family of intact reserve circuits carrying at most one auxiliary copy each
provides an eligible donor whenever it beats the twenty-port incidence bound. -/
theorem boundaryCircuit_absorb_positiveAux
    (label : V → FiveCorners.L) (residual real : Finset E)
    (X : FiveActual.Exceptional (G.boundaryCircuitSystem label) residual)
    {I : Type} [Fintype I] (cs : I → Circuit (G.boundaryCircuitSystem label))
    (unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j)
    (disjoint : ∀ i, Disjoint residual.val (cs i).edges)
    (crossR : ∀ e ∈ residual, label (G.tail e) ≠ label (G.head e))
    (crossC : ∀ i e, e ∈ (cs i).edges → label (G.tail e) ≠ label (G.head e))
    (one : ∀ i, ∃ aux : E, ∀ e ∈ (cs i).edges, e ∉ real → e = aux)
    [DecidableEq V] (d : ℕ) (degree : ∀ v : V, (real.filter (G.Incides v)).card ≤ d)
    (room : 20 * d < Fintype.card I) :
    ∃ i, HasDecomposition (G.boundaryCircuitSystem label) (residual.val + (cs i).edges) := by
  apply X.clean_donor real cs unique disjoint crossR crossC one d _ room
  intro p
  refine (card_le_card ?_).trans (degree p.2)
  intro e he
  obtain ⟨he, hport⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, G.boundaryCircuit_hits_incides label p e hport⟩

#audit_mathlib_axioms boundaryCircuit_donor_zeroAux
#audit_mathlib_axioms boundary_exceptional_of_full_coordinates
#audit_mathlib_axioms boundaryCircuit_absorb_zeroAux
#audit_mathlib_axioms boundaryCircuit_absorb_positiveAux

end Stiebitz.Multigraph
