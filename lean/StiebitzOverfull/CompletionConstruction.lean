import StiebitzOverfull.Contracts
import StiebitzOverfull.RegularizationGroups
import StiebitzOverfull.SlotAllocation
import StiebitzOverfull.CompletionAssembly

/-! Preparing the fresh vertices in the bounded regular completion. -/

open Finset
open scoped BigOperators

namespace Stiebitz

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The two slot columns before cyclic assignment. A low-capacity even shore is
    measured by the signed slack of §2. -/
structure DeficitSplit (G : Multigraph V E) (q : ℕ) where
  left : V → ℕ
  right : V → ℕ
  row : ∀ v, left v + right v = q - G.degree v
  left_cap : ∀ v, left v ≤ (q + 1) / 2
  right_cap : ∀ v, right v ≤ (q + 1) / 2
  left_total : (∑ v, left v) ≤ (∑ v, right v) + 1
  right_total : (∑ v, right v) ≤ (∑ v, left v) + 1
  shore : ∀ S : Finset V, Even S.card → G.slack q S < (q : ℤ) →
    (2 * (∑ v ∈ S, left v) + 2 * (G.insideEdges S).card ≤ q * S.card) ∧
    (2 * (∑ v ∈ S, right v) + 2 * (G.insideEdges S).card ≤ q * S.card)

/-- The required slot-splitting statement before any choice of new vertices. -/
def DeficitSplittingTheorem : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (q : ℕ), G.maxDegree ≤ q → G.OddCapacity q → Nonempty (DeficitSplit G q)

/-- The data for completing the remaining degrees on fresh vertices. The original
    graph is already maximally augmented when the scaled deficit bound is invoked. -/
structure CompletionPreparation (G : Multigraph V E) (q μ : ℕ) where
  half : ℕ
  loadCap : ℕ
  half_pos : 0 < half
  lower : q + 2 * μ ≤ μ * (half + half)
  upper : μ * (half + half) < q + 4 * μ
  slots : G.CyclicSlotAssignment q μ half loadCap
  load_small : 4 * loadCap ≤ q + 20 * μ
  load_lt_half : 2 * loadCap < q
  even_order : Even (G.order + (half + half) + G.order % 2)
  order_bound : 4 * μ * (G.order + (half + half) + G.order % 2) ≤ 20 * q + 19 * μ

theorem prepare_completion (G : Multigraph V E) (q μ : ℕ)
    (hμ : 0 < μ) (hqμ : 64 * μ ≤ q) (hn : μ * G.order ≤ 4 * q)
    (hB : 4 * μ * G.totalDeficit q univ ≤ q * q + 18 * μ * q + μ * μ)
    (split : DeficitSplit G q) : Nonempty (CompletionPreparation G q μ) := by
  have hq : 0 < q := by omega
  obtain ⟨t, ⟨r, rfl⟩, hlow, hupp, heven, hord⟩ := exists_evenPadding G.order q μ hμ hq hn
  have hr : 0 < r := by
    by_contra! hz
    have hr0 : r = 0 := by omega
    simp [hr0] at hlow
    omega
  let t := r + r
  let B := G.totalDeficit q univ
  let c := SlotAllocation.ceilingLoad B t
  have hct := SlotAllocation.ceilingLoad_mul_le B t
  have hc := scaled_load_bound q μ B t c hμ hlow hB hct
  have hc2 := load_lt_half q μ c hμ hqμ hc
  have havg : (∑ v, split.left v) + (∑ v, split.right v) ≤ (r + r) * c := by
    rw [← Finset.sum_add_distrib]
    simp_rw [split.row]
    exact SlotAllocation.le_mul_ceilingLoad B t (by dsimp [t]; omega)
  have hpair : (q + 1) / 2 ≤ r * μ := by
    rw [Nat.mul_add, Nat.mul_comm μ r] at hlow
    omega
  have hsmall (S : Finset V) (hS : Even S.card)
      (hslack : q * S.card < q + 2 * (G.insideEdges S).card) :
      (2 * (G.insideEdges S).card + 2 * (∑ v ∈ S, split.left v) ≤ q * S.card) ∧
      (2 * (G.insideEdges S).card + 2 * (∑ v ∈ S, split.right v) ≤ q * S.card) := by
    have hi : G.slack q S < (q : ℤ) := by
      unfold Multigraph.slack
      apply sub_lt_iff_lt_add.mpr
      exact_mod_cast hslack
    exact ⟨by simpa only [Nat.add_comm] using (split.shore S hS hi).1,
      by simpa only [Nat.add_comm] using (split.shore S hS hi).2⟩
  obtain ⟨slots⟩ := G.exists_cyclic_slot_assignment q μ r c hr split.left split.right split.row
    (fun v => (split.left_cap v).trans hpair) (fun v => (split.right_cap v).trans hpair)
    split.left_total split.right_total havg hc2.le hsmall
  exact ⟨⟨r, c, hr, hlow, hupp, slots, hc, hc2, heven, hord⟩⟩

/-- The completed degree supply on the fresh vertices, with at most one extra
    parity vertex. The old-to-fresh slot matrix is extended by a zero column
    when that extra vertex is needed. -/
structure FreshSupply (G : Multigraph V E) (q μ : ℕ) (P : CompletionPreparation G q μ) where
  vertices : Type
  copies : Type
  [finiteVertices : Fintype vertices]
  [decidableVertices : DecidableEq vertices]
  [finiteCopies : Fintype copies]
  graph : Multigraph vertices copies
  slots : V → vertices → ℕ
  row : ∀ v, ∑ w, slots v w = q - G.degree v
  cap : ∀ v w, slots v w ≤ μ
  load : ∀ w, (∑ v, slots v w) ≤ P.loadCap
  safe : ∀ S : Finset V, Even S.card → ∀ w,
    2 * (G.insideEdges S).card + 2 * (∑ v ∈ S, slots v w) ≤ q * S.card
  demand : ∀ w, graph.degree w = q - ∑ v, slots v w
  multiplicity_bound : graph.maxMultiplicity ≤ μ
  size : Fintype.card vertices = P.half + P.half + G.order % 2

/-- Realising the fresh demands after the slot allocation. -/
def FreshSupplyTheorem : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (q μ : ℕ) (P : CompletionPreparation G q μ),
    G.maxDegree ≤ q → 0 < μ → 64 * μ ≤ q → Nonempty (FreshSupply G q μ P)

theorem completion_of_preparation_and_supply (G : Multigraph V E) (q μ : ℕ)
    (P : CompletionPreparation G q μ) (supply : FreshSupply G q μ P)
    (hD : 64 * μ ≤ q) (hdegree : G.maxDegree ≤ q) (hcap : G.OddCapacity q)
    (hμ : G.maxMultiplicity ≤ μ) : Nonempty (CompletionPackage G q μ) := by
  classical
  let _ := supply.finiteVertices
  let _ := supply.decidableVertices
  let _ := supply.finiteCopies
  let R := G.joinWithSlots supply.graph supply.slots
  have hsize : R.order = G.order + (P.half + P.half) + G.order % 2 := by
    change Fintype.card (V ⊕ supply.vertices) = _
    simp only [Fintype.card_sum, supply.size, Multigraph.order, Nat.add_assoc]
  have hloadq : P.loadCap ≤ q := by have := P.load_lt_half; omega
  have heven : Even (Fintype.card V + Fintype.card supply.vertices) := by
    rw [supply.size, ← Nat.add_assoc]
    exact P.even_order
  have hsize' : Fintype.card supply.vertices ≤ (P.half + P.half) + 1 := by
    rw [supply.size]
    omega
  have hreg := G.joinWithSlots_regular supply.graph supply.slots hdegree supply.row
    (fun w => (supply.load w).trans hloadq) supply.demand
  have hmult := G.joinWithSlots_maxMultiplicity_le supply.graph supply.slots hμ
    supply.multiplicity_bound supply.cap
  have hcut := G.joinWithSlots_oddCuts supply.graph supply.slots hdegree hμ supply.multiplicity_bound
    hcap supply.row supply.load supply.cap supply.demand supply.safe hD heven
    (show Even (P.half + P.half) from ⟨P.half, rfl⟩) hsize' P.upper P.load_small
  exact ⟨⟨_, _, R, G.joinWithSlotsEmbedding supply.graph supply.slots,
    hsize ▸ P.even_order, hreg, hmult, hcut, hsize ▸ P.order_bound⟩⟩

theorem boundedCompletion_of_split_and_supply
    (split : DeficitSplittingTheorem) (supply : FreshSupplyTheorem) : BoundedCompletion := by
  classical
  intro V E _ _ _ G q μ hμ hdegree hmult hD horder hcap
  have hq : 0 < q := by omega
  obtain ⟨F, fF, H, ⟨emb⟩, hfeas, hmax⟩ := G.exists_maximalAugmentation ⟨hdegree, hmult, hcap⟩
  let _ : Fintype F := fF
  have hB := H.maximalAugmentation_scaled_totalDeficit hfeas hmax horder hq
  obtain ⟨s⟩ := split H q hfeas.1 hfeas.2.2
  obtain ⟨P⟩ := prepare_completion H q μ hμ hD horder hB s
  obtain ⟨Y⟩ := supply H q μ P hfeas.1 hμ hD
  obtain ⟨pack⟩ := completion_of_preparation_and_supply H q μ P Y hD hfeas.1 hfeas.2.2 hfeas.2.1
  exact ⟨{ pack with embed :=
    { vertex := pack.embed.vertex
      edge := emb.edge.trans pack.embed.edge
      tail_eq := fun e => (pack.embed.tail_eq (emb.edge e)).trans
        (congrArg pack.embed.vertex (emb.tail_eq e))
      head_eq := fun e => (pack.embed.head_eq (emb.edge e)).trans
        (congrArg pack.embed.vertex (emb.head_eq e)) } }⟩

end Stiebitz
