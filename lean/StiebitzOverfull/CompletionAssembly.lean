import StiebitzOverfull.BalancedDegrees
import StiebitzOverfull.Regularization
import Mathlib.Data.Fintype.BigOperators

/-!
# Assembling the regular completion from placed slots

Old edges, fresh internal edges and old--fresh slot edges occupy disjoint types
of edge copies. The cut estimates therefore apply to an actual supergraph.
-/

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V W E I : Type}

/-- The distinct slots placed between any old--fresh pair of vertices. -/
abbrev CrossSlot (x : V → W → ℕ) := Σ v, Σ w, Fin (x v w)

abbrev CompletionEdge (E I : Type) (x : V → W → ℕ) := E ⊕ (I ⊕ CrossSlot x)

variable (F : Multigraph V E) (H : Multigraph W I) (x : V → W → ℕ)

/-- Glue two disjoint multigraphs along the prescribed old--fresh slots. -/
def joinWithSlots : Multigraph (V ⊕ W) (CompletionEdge E I x) where
  tail
    | .inl e => .inl (F.tail e)
    | .inr (.inl i) => .inr (H.tail i)
    | .inr (.inr slot) => .inl slot.1
  head
    | .inl e => .inl (F.head e)
    | .inr (.inl i) => .inr (H.head i)
    | .inr (.inr slot) => .inr slot.2.1
  loopless
    | .inl e => fun h => F.loopless e (Sum.inl.inj h)
    | .inr (.inl i) => fun h => H.loopless i (Sum.inr.inj h)
    | .inr (.inr _) => Sum.inl_ne_inr

def joinWithSlotsEmbedding : F.Embedding (F.joinWithSlots H x) where
  vertex := Function.Embedding.inl
  edge := Function.Embedding.inl
  tail_eq _ := rfl
  head_eq _ := rfl

variable [Fintype V] [Fintype W] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
private theorem completion_card_filter (P : CompletionEdge E I x → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun e : E => P (.inl e)).card +
      (Finset.univ.filter fun i : I => P (.inr (.inl i))).card +
      (Finset.univ.filter fun s : CrossSlot x => P (.inr (.inr s))).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]
  ac_rfl

omit [DecidableEq V] [DecidableEq W] in
private theorem cross_card_filter (P : V → W → Prop) [∀ v w, Decidable (P v w)] :
    ((Finset.univ : Finset (CrossSlot x)).filter fun s => P s.1 s.2.1).card =
      ∑ v : V, ∑ w : W, if P v w then x v w else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hp : P v w <;> simp [hp]

theorem joinWithSlots_degree_old (v : V) :
    (F.joinWithSlots H x).degree (Sum.inl v) = F.degree v + ∑ w : W, x v w := by
  unfold degree incidentEdges
  rw [completion_card_filter]
  simp only [Incides, joinWithSlots, Sum.inl.injEq, Sum.inr_ne_inl, or_false, Finset.filter_false,
    Finset.card_empty, add_zero]
  rw [cross_card_filter x (fun a _ => a = v)]
  have hsum : (∑ a : V, ∑ w : W, if a = v then x a w else 0) = ∑ w : W, x v w := by
    rw [Finset.sum_comm]
    simp
  rw [hsum]
  rfl

theorem joinWithSlots_degree_fresh (w : W) :
    (F.joinWithSlots H x).degree (Sum.inr w) = H.degree w + ∑ v : V, x v w := by
  unfold degree incidentEdges
  rw [completion_card_filter]
  simp only [Incides, joinWithSlots, Sum.inr.injEq, Sum.inl_ne_inr, false_or, Finset.filter_false,
    Finset.card_empty, zero_add]
  rw [cross_card_filter x (fun _ b => b = w)]
  simp
  rfl

theorem joinWithSlots_multiplicity_old (u v : V) :
    (F.joinWithSlots H x).multiplicity (Sum.inl u) (Sum.inl v) = F.multiplicity u v := by
  unfold multiplicity edgesBetween
  rw [completion_card_filter]
  simp [HasEndpoints, joinWithSlots]
  rfl

theorem joinWithSlots_multiplicity_fresh (u v : W) :
    (F.joinWithSlots H x).multiplicity (Sum.inr u) (Sum.inr v) = H.multiplicity u v := by
  unfold multiplicity edgesBetween
  rw [completion_card_filter]
  simp [HasEndpoints, joinWithSlots]
  rfl

theorem joinWithSlots_multiplicity_cross (v : V) (w : W) :
    (F.joinWithSlots H x).multiplicity (Sum.inl v) (Sum.inr w) = x v w := by
  unfold multiplicity edgesBetween
  rw [completion_card_filter]
  simp only [HasEndpoints, joinWithSlots, Sum.inr_ne_inl, Sum.inl_ne_inr, Sum.inl.injEq,
    Sum.inr.injEq, and_false, false_and, or_false, Finset.filter_false, Finset.card_empty, zero_add]
  rw [cross_card_filter x (fun a b => a = v ∧ b = w)]
  calc
    _ = ∑ a : V, if a = v then x a w else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = v <;> simp [ha]
    _ = _ := by simp

theorem joinWithSlots_regular {q : ℕ} (hF : F.maxDegree ≤ q)
    (hrow : ∀ v, ∑ w : W, x v w = q - F.degree v)
    (hcol : ∀ w, (∑ v : V, x v w) ≤ q)
    (hH : ∀ w, H.degree w = q - ∑ v : V, x v w) : (F.joinWithSlots H x).Regular q := by
  rintro (v | w)
  · rw [F.joinWithSlots_degree_old H x v, hrow v]
    have hv := (F.degree_le_maxDegree v).trans hF
    omega
  · rw [F.joinWithSlots_degree_fresh H x w, hH w]
    have hw := hcol w
    omega

theorem joinWithSlots_maxMultiplicity_le {μ : ℕ} (hF : F.maxMultiplicity ≤ μ)
    (hH : H.maxMultiplicity ≤ μ) (hslot : ∀ v w, x v w ≤ μ) :
    (F.joinWithSlots H x).maxMultiplicity ≤ μ := by
  refine ((F.joinWithSlots H x).maxMultiplicity_le_iff _).mpr ?_
  rintro (u | u) (v | v)
  · rw [F.joinWithSlots_multiplicity_old H x]
    exact (F.maxMultiplicity_le_iff _).mp hF u v
  · rw [F.joinWithSlots_multiplicity_cross H x]
    exact hslot u v
  · rw [(F.joinWithSlots H x).multiplicity_comm, F.joinWithSlots_multiplicity_cross H x]
    exact hslot v u
  · rw [F.joinWithSlots_multiplicity_fresh H x]
    exact (H.maxMultiplicity_le_iff _).mp hH u v

omit [Fintype V] [Fintype W] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq W] in
/-- Regard an old-vertex shore as a shore of the assembled graph. -/
def oldLift (S : Finset V) (W : Type) : Finset (V ⊕ W) := S.map Function.Embedding.inl

omit [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq W] in
def freshShore (V W : Type) [Fintype W] : Finset (V ⊕ W) :=
  (Finset.univ : Finset W).map Function.Embedding.inr

omit [Fintype V] [Fintype W] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq W] in
@[simp] theorem mem_oldLift_inl {S : Finset V} {v : V} : Sum.inl v ∈ oldLift S W ↔ v ∈ S := by
  simp [oldLift]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq W] in
@[simp] theorem not_mem_oldLift_inr (S : Finset V) (w : W) : Sum.inr w ∉ oldLift S W := by
  simp [oldLift]

omit [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq W] in
@[simp] theorem mem_freshShore_inr (w : W) : Sum.inr w ∈ freshShore V W := by
  simp [freshShore]

omit [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq W] in
@[simp] theorem not_mem_freshShore_inl (v : V) : Sum.inl v ∉ freshShore V W := by
  simp [freshShore]

omit [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq W] in
@[simp] theorem freshShore_card : (freshShore V W).card = Fintype.card W := by
  simp [freshShore]

omit [Fintype E] [Fintype I] in
theorem freshShore_compl : (freshShore V W)ᶜ = oldLift (Finset.univ : Finset V) W := by
  ext z
  cases z <;> simp

omit [Fintype E] [Fintype I] in
theorem exists_oldLift_of_subset_freshShore_compl {U : Finset (V ⊕ W)}
    (hU : U ⊆ (freshShore V W)ᶜ) : ∃ S : Finset V, U = oldLift S W := by
  refine ⟨Finset.univ.filter (fun v : V => Sum.inl v ∈ U), ?_⟩
  ext z
  cases z with
  | inl v => simp
  | inr w => simp [show Sum.inr w ∉ U from fun h => (Finset.mem_compl.mp (hU h))
      (mem_freshShore_inr w)]

theorem joinWithSlots_insideOld_card (S : Finset V) :
    ((F.joinWithSlots H x).insideEdges (oldLift S W)).card = (F.insideEdges S).card := by
  unfold insideEdges
  rw [completion_card_filter]
  simp [joinWithSlots]

theorem joinWithSlots_between_old_fresh (S : Finset V) (w : W) :
    ((F.joinWithSlots H x).betweenEdges (oldLift S W) {Sum.inr w}).card = ∑ v ∈ S, x v w := by
  unfold betweenEdges
  rw [completion_card_filter]
  simp only [joinWithSlots, Finset.mem_singleton, mem_oldLift_inl, not_mem_oldLift_inr,
    Sum.inl_ne_inr, Sum.inr.injEq, and_false, false_and, or_false, Finset.filter_false,
    Finset.card_empty, zero_add]
  rw [cross_card_filter x (fun a b => a ∈ S ∧ b = w)]
  calc
    _ = ∑ a : V, if a ∈ S then x a w else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ S <;> simp [ha]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem joinWithSlots_fresh_load (w : W) :
    ((F.joinWithSlots H x).betweenEdges {Sum.inr w} (freshShore V W)ᶜ).card = ∑ v : V, x v w := by
  rw [(F.joinWithSlots H x).betweenEdges_comm, freshShore_compl, F.joinWithSlots_between_old_fresh]

theorem joinWithSlots_oddCuts {q μ c t : ℕ} (hF : F.maxDegree ≤ q)
    (hFμ : F.maxMultiplicity ≤ μ) (hHμ : H.maxMultiplicity ≤ μ) (hcap : F.OddCapacity q)
    (hrow : ∀ v, ∑ w : W, x v w = q - F.degree v)
    (hcol : ∀ w, (∑ v : V, x v w) ≤ c) (hslotcap : ∀ v w, x v w ≤ μ)
    (hdegree : ∀ w, H.degree w = q - ∑ v : V, x v w)
    (hplace : ∀ (S : Finset V), Even S.card → ∀ w,
      2 * (F.insideEdges S).card + 2 * (∑ v ∈ S, x v w) ≤ q * S.card)
    (hD : 64 * μ ≤ q) (heven : Even (Fintype.card V + Fintype.card W)) (htEven : Even t)
    (hTcard : Fintype.card W ≤ t + 1) (ht : μ * t < q + 4 * μ) (hc : 4 * c ≤ q + 20 * μ) :
    (F.joinWithSlots H x).OddCutsAtLeast q := by
  classical
  let R := F.joinWithSlots H x
  have hcq : c ≤ q := by omega
  have hreg := F.joinWithSlots_regular H x hF hrow (fun w => (hcol w).trans hcq) hdegree
  have hμ := F.joinWithSlots_maxMultiplicity_le H x hFμ hHμ hslotcap
  have hReven : Even R.order := by simpa [order, Fintype.card_sum] using heven
  refine R.completion_oddCuts (freshShore V W) hreg hμ hD hReven htEven (by simpa using hTcard)
    ht hc ?_ ?_ ?_
  · rintro (v | w) hw
    · exact (not_mem_freshShore_inl v hw).elim
    · simpa only [R, F.joinWithSlots_fresh_load] using hcol w
  · intro U hU hodd
    obtain ⟨S, rfl⟩ := exists_oldLift_of_subset_freshShore_compl hU
    change 2 * ((F.joinWithSlots H x).insideEdges (oldLift S W)).card ≤ q * ((oldLift S W).card - 1)
    rw [F.joinWithSlots_insideOld_card, oldLift, Finset.card_map]
    exact hcap S (by simpa only [oldLift, Finset.card_map] using hodd)
  · rintro (v | w) hw U hU hevenU
    · exact (not_mem_freshShore_inl v hw).elim
    · obtain ⟨S, rfl⟩ := exists_oldLift_of_subset_freshShore_compl hU
      change 2 * ((F.joinWithSlots H x).insideEdges (oldLift S W)).card +
        2 * ((F.joinWithSlots H x).betweenEdges (oldLift S W) {Sum.inr w}).card ≤ q * (oldLift S W).card
      rw [F.joinWithSlots_insideOld_card, F.joinWithSlots_between_old_fresh, oldLift, Finset.card_map]
      exact hplace S (by simpa only [oldLift, Finset.card_map] using hevenU) w

end Stiebitz.Multigraph
