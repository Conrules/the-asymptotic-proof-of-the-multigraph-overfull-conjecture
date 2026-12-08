import StiebitzOverfull.BoundaryRepairInventory
import Upstream.BoundaryCircuitBridge

/-! From repaired colour inventories to a compatible circuit decomposition
of the augmented boundary, using all undirected label cuts. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

open Overfull ContractCircuit

variable {V E L I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype L] [DecidableEq L] [DecidableEq I] (G : Multigraph V E)

omit [Fintype E] [DecidableEq E] in
private theorem even_filter_inventory (B C : Multiset E) (P : E → Prop) [DecidablePred P]
    (hB : Even (B.filter P).card) (hC : Even (C.filter P).card) :
    Even ((B + C).filter P).card := by
  rw [Multiset.filter_add, Multiset.card_add]
  exact hB.add hC

omit [Fintype E] [DecidableEq E] in
private theorem even_filter_inventory_sum (s : Finset I) (f : I → Multiset E)
    (P : E → Prop) [DecidablePred P] (h : ∀ i ∈ s, Even ((f i).filter P).card) :
    Even (((∑ i ∈ s, f i)).filter P).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact even_filter_inventory _ _ _ (h i (mem_insert_self ..))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Select at most 120 supplemental colours, reconstruct their exact copy
inventory, and decompose the repaired quotient up to the five-label
exception. Only the evenness and cut-admissibility of the supplied initial
colour inventories are necessary. -/
theorem boundaryCircuit_repaired_decomposition
    (label : V → L) (anchor : L) (hsmall : Fintype.card L ≤ 5)
    (all marked : Finset E) (available : Finset I) (classes : I → Finset E)
    (hPartition : all.val = marked.val + ∑ i ∈ available, (classes i).val)
    (cross : ∀ e ∈ all, label (G.tail e) ≠ label (G.head e))
    (hMarkedEven : ∀ T : Finset L, Even (((G.onEdges marked).cutEdges
      (univ.filter (fun v => label v ∈ T))).card))
    (hMarkedDegree : ∀ (T : Finset L) (v : V),
      (G.onEdges marked).cutDegree (univ.filter (fun w => label w ∈ T)) v ≤ 3)
    (hGood : ∀ i ∈ available, ∀ (T : Finset L) (v : V),
      0 ≤ (G.onEdges (classes i)).endpointCutSlack (univ.filter (fun w => label w ∈ T)) v ∧
      Even ((G.onEdges (classes i)).endpointCutSlack (univ.filter (fun w => label w ∈ T)) v))
    (hEven : ∀ i ∈ available, ∀ T : Finset L,
      Even (((G.onEdges (classes i)).cutEdges (univ.filter (fun v => label v ∈ T))).card))
    (hWhole : ∀ (T : Finset L) (v : V),
      0 ≤ (G.onEdges all).endpointCutSlack (univ.filter (fun w => label w ∈ T)) v) :
    ∃ (chosen : Finset I) (repaired : Finset E), chosen ⊆ available ∧ chosen.card ≤ 120 ∧
      repaired.val = marked.val + ∑ i ∈ chosen, (classes i).val ∧
      all.val = repaired.val + ∑ i ∈ available \ chosen, (classes i).val ∧
      ∃ (circuits : List (Circuit (G.boundaryCircuitSystem label))) (residual : Finset E),
        (circuits.map Circuit.edges).sum + residual.val = repaired.val ∧
        (residual = ∅ ∨ FiveActual.ExceptionalOn (G.boundaryCircuitSystem label) univ residual) := by
  let lift (T : Finset L) : Finset V := univ.filter (fun v => label v ∈ T)
  let cuts := (labelCutRepresentatives anchor).image lift
  have nCuts : cuts.card ≤ 15 :=
    card_image_le.trans (card_labelCutRepresentatives_le_fifteen anchor hsmall)
  obtain ⟨chosen, repaired, hsub, hcap, hRepaired, hRest, hCut⟩ :=
    G.boundaryRepairInventory all marked available classes hPartition cuts nCuts
      (fun U hU => by obtain ⟨T, _, rfl⟩ := mem_image.mp hU; exact hMarkedEven T)
      (fun U hU v => by obtain ⟨T, _, rfl⟩ := mem_image.mp hU; exact hMarkedDegree T v)
      (fun i hi U hU v => by obtain ⟨T, _, rfl⟩ := mem_image.mp hU; exact hGood i hi T v)
      (fun U hU v => by obtain ⟨T, _, rfl⟩ := mem_image.mp hU; exact hWhole T v)
  refine ⟨chosen, repaired, hsub, hcap, hRepaired, hRest, ?_⟩
  have hRealSlack (T : Finset L) (v : V) :
      0 ≤ (G.onEdges repaired).endpointCutSlack (lift T) v := by
    by_cases h₀ : T = ∅
    · subst T
      simp [lift, endpointCutSlack, cutDegree, cutEdges, betweenEdges]
    by_cases h₁ : T = univ
    · subst T
      simp [lift, endpointCutSlack, cutDegree, cutEdges, betweenEdges]
    cases mem_labelCutRepresentatives_or_compl anchor T (nonempty_iff_ne_empty.mpr h₀) h₁ with
    | inl h => exact hCut _ (mem_image.mpr ⟨T, h, rfl⟩) v
    | inr h =>
      have hc := hCut _ (mem_image.mpr ⟨Tᶜ, h, rfl⟩) v
      have hlift : lift Tᶜ = (lift T)ᶜ := by
        ext v
        simp [lift]
      rw [hlift] at hc
      simpa [endpointCutSlack, cutDegree] using hc
  apply G.boundaryCircuit_decompose label repaired hsmall
  apply G.boundaryCircuit_instance label repaired
  · intro e he
    apply cross e
    change e ∈ all.val
    rw [hRest]
    exact Multiset.mem_add.mpr (Or.inl he)
  · intro T
    have hcard (S : Finset E) :
        ((G.onEdges S).cutEdges (lift T)).card = (S.val.filter (fun e => e ∈ G.cutEdges (lift T))).card :=
      G.inventoryCut_card S (lift T)
    have hmain : Even ((repaired.val.filter (fun e => e ∈ G.cutEdges (lift T))).card) := by
      rw [hRepaired]
      apply even_filter_inventory
      · rw [← hcard]
        exact hMarkedEven T
      · apply even_filter_inventory_sum
        intro i hi
        rw [← hcard]
        exact hEven i (hsub hi) T
    have he : Even (repaired.filter (fun e => e ∈ G.cutEdges (lift T))).card := by
      change Even ((repaired.filter (fun e => e ∈ G.cutEdges (lift T))).val.card)
      convert hmain using 1
      apply congrArg Multiset.card
      ext e
      simp
    convert he using 1
    apply congrArg Finset.card
    ext e
    simp [lift, and_comm]
  · intro T v
    have h := hRealSlack T v
    rw [← G.inventorySlack_eq_endpointCutSlack, inventorySlack] at h
    have finsetCut : G.cutEdges (lift T) ∩ repaired = repaired.filter (fun e => e ∈ G.cutEdges (lift T)) := by
      ext e
      simp [and_comm]
    have hn : 2 * ((G.cutEdges (lift T) ∩ repaired).filter (G.Incides v)).card ≤
        (G.cutEdges (lift T) ∩ repaired).card := by
      rw [finsetCut, filter_filter]
      exact_mod_cast (sub_nonneg.mp h)
    convert hn using 3 <;> ext e <;> simp [lift]

#audit_mathlib_axioms boundaryCircuit_repaired_decomposition

end Stiebitz.Multigraph
