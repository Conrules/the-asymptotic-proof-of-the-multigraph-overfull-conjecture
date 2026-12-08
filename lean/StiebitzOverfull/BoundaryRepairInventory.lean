import StiebitzOverfull.BoundaryRepair
import StiebitzOverfull.BoundaryRestriction
import StiebitzOverfull.AxiomAudit

/-! Reassemble the actual augmented inventory after selecting at most 120
repair colours. The cut estimates concern edge copies, so parallel edges
are preserved individually. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E)

/-- Slack at an endpoint of an inventory of copies on a shore. -/
def inventorySlack (B : Multiset E) (T : Finset V) (v : V) : ℤ :=
  ((B.filter (fun e => e ∈ G.cutEdges T)).card : ℤ) -
    2 * ((B.filter (fun e => e ∈ G.cutEdges T ∧ G.Incides v e)).card : ℤ)

theorem inventorySlack_add (B C : Multiset E) (T : Finset V) (v : V) :
    G.inventorySlack (B + C) T v = G.inventorySlack B T v + G.inventorySlack C T v := by
  simp only [inventorySlack, Multiset.filter_add, Multiset.card_add, Nat.cast_add]
  ring

theorem inventorySlack_sum {I : Type} (s : Finset I) (entry : I → Multiset E)
    (T : Finset V) (v : V) :
    G.inventorySlack (∑ i ∈ s, entry i) T v = ∑ i ∈ s, G.inventorySlack (entry i) T v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inventorySlack]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, G.inventorySlack_add, ih]

theorem inventoryCut_card (B : Finset E) (T : Finset V) :
    ((G.onEdges B).cutEdges T).card = (B.val.filter (fun e => e ∈ G.cutEdges T)).card := by
  classical
  let forget : ↥B ↪ E := Function.Embedding.subtype (fun e => e ∈ B)
  have one : ((G.onEdges B).cutEdges T).map forget = B.filter (fun e => e ∈ G.cutEdges T) := by
    apply Finset.Subset.antisymm
    · intro e he
      obtain ⟨f, hcut, rfl⟩ := mem_map.mp he
      exact mem_filter.mpr ⟨f.property, G.mem_cutEdges.mpr ((G.onEdges B).mem_cutEdges.mp hcut)⟩
    · intro e he
      obtain ⟨he, hcut⟩ := mem_filter.mp he
      exact mem_map.mpr ⟨⟨e, he⟩, (G.onEdges B).mem_cutEdges.mpr (G.mem_cutEdges.mp hcut), rfl⟩
  have hA := congrArg Finset.card one
  rw [card_map] at hA
  exact hA.trans (congrArg Multiset.card (Multiset.filter_congr (fun _ _ => Iff.rfl)))

theorem inventoryCutDegree (B : Finset E) (T : Finset V) (v : V) :
    (G.onEdges B).cutDegree T v = (B.val.filter (fun e => e ∈ G.cutEdges T ∧ G.Incides v e)).card := by
  classical
  let forget : ↥B ↪ E := Function.Embedding.subtype (fun e => e ∈ B)
  have two : (((G.onEdges B).cutEdges T).filter ((G.onEdges B).Incides v)).map forget =
      B.filter (fun e => e ∈ G.cutEdges T ∧ G.Incides v e) := by
    apply Finset.Subset.antisymm
    · intro e he
      obtain ⟨f, hf, rfl⟩ := mem_map.mp he
      obtain ⟨cut, inc⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨f.property, G.mem_cutEdges.mpr ((G.onEdges B).mem_cutEdges.mp cut), inc⟩
    · intro e he
      obtain ⟨he, cut, inc⟩ := mem_filter.mp he
      exact mem_map.mpr ⟨⟨e, he⟩, mem_filter.mpr ⟨
        (G.onEdges B).mem_cutEdges.mpr (G.mem_cutEdges.mp cut), inc⟩, rfl⟩
  have hB := congrArg Finset.card two
  rw [card_map] at hB
  exact hB.trans (congrArg Multiset.card (Multiset.filter_congr (fun _ _ => Iff.rfl)))

theorem inventorySlack_eq_endpointCutSlack (B : Finset E) (T : Finset V) (v : V) :
    G.inventorySlack B.val T v = (G.onEdges B).endpointCutSlack T v := by
  rw [endpointCutSlack, G.inventoryCut_card, G.inventoryCutDegree, inventorySlack]

/-- The class selection of Appendix B on actual edge-copy inventories.
The resulting repair contains every marked copy and complete supplemental
classes. Its multiset equality makes preservation of the rest explicit. -/
theorem boundaryRepairInventory {I : Type} [DecidableEq I]
    (all marked : Finset E) (available : Finset I) (classes : I → Finset E)
    (hPartition : all.val = marked.val + ∑ i ∈ available, (classes i).val)
    (cuts : Finset (Finset V)) (hcuts : cuts.card ≤ 15)
    (hMarkedEven : ∀ T ∈ cuts, Even (((G.onEdges marked).cutEdges T).card))
    (hMarkedDegree : ∀ T ∈ cuts, ∀ v, (G.onEdges marked).cutDegree T v ≤ 3)
    (hGood : ∀ i ∈ available, ∀ T ∈ cuts, ∀ v,
      0 ≤ (G.onEdges (classes i)).endpointCutSlack T v ∧
      Even ((G.onEdges (classes i)).endpointCutSlack T v))
    (hWhole : ∀ T ∈ cuts, ∀ v, 0 ≤ (G.onEdges all).endpointCutSlack T v) :
    ∃ (chosen : Finset I) (repaired : Finset E), chosen ⊆ available ∧ chosen.card ≤ 120 ∧
      repaired.val = marked.val + ∑ i ∈ chosen, (classes i).val ∧
      all.val = repaired.val + ∑ i ∈ available \ chosen, (classes i).val ∧
      ∀ T ∈ cuts, ∀ v, 0 ≤ (G.onEdges repaired).endpointCutSlack T v := by
  let J := G.onEdges marked
  have hsum (T : Finset V) (v : V) :
      G.inventorySlack all.val T v = J.endpointCutSlack T v +
        ∑ i ∈ available, (G.onEdges (classes i)).endpointCutSlack T v := by
    rw [hPartition, G.inventorySlack_add, G.inventorySlack_sum]
    simp [J, G.inventorySlack_eq_endpointCutSlack]
  obtain ⟨chosen, hsub, hcap, hrepair⟩ := J.supplemental_boundary_colours cuts hcuts available
    (fun i T v => (G.onEdges (classes i)).endpointCutSlack T v)
    hMarkedEven hMarkedDegree hGood (by
      intro T hT v
      rw [← hsum, G.inventorySlack_eq_endpointCutSlack]
      exact hWhole T hT v)
  have hsplit : all.val =
      (marked.val + ∑ i ∈ chosen, (classes i).val) + ∑ i ∈ available \ chosen, (classes i).val := by
    rw [hPartition, add_assoc, add_comm (∑ i ∈ chosen, (classes i).val), sum_sdiff hsub]
  have hn : (marked.val + ∑ i ∈ chosen, (classes i).val).Nodup := by
    have h := all.nodup
    rw [hsplit] at h
    exact (Multiset.nodup_add.mp h).1
  let repaired : Finset E := ⟨_, hn⟩
  refine ⟨chosen, repaired, hsub, hcap, rfl, hsplit, fun T hT v => ?_⟩
  rw [← G.inventorySlack_eq_endpointCutSlack]
  change 0 ≤ G.inventorySlack (marked.val + ∑ i ∈ chosen, (classes i).val) T v
  rw [G.inventorySlack_add, G.inventorySlack_sum]
  simpa [J, G.inventorySlack_eq_endpointCutSlack] using hrepair T hT v

#audit_mathlib_axioms boundaryRepairInventory

end Stiebitz.Multigraph
