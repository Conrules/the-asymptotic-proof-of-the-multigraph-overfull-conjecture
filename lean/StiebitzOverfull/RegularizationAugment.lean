import StiebitzOverfull.RegularizationTight
import Mathlib.Data.Fintype.Option

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} (G : Multigraph V E)

/-- An edge-preserving embedding on a fixed vertex set. -/
structure SpanningEmbedding {F : Type} (H : Multigraph V F) where
  edge : E ↪ F
  tail_eq (e : E) : H.tail (edge e) = G.tail e
  head_eq (e : E) : H.head (edge e) = G.head e

def SpanningEmbedding.toEmbedding {F : Type} {H : Multigraph V F}
    (f : G.SpanningEmbedding H) : G.Embedding H :=
  ⟨Function.Embedding.refl V, f.edge, f.tail_eq, f.head_eq⟩

def SpanningEmbedding.refl : G.SpanningEmbedding G :=
  ⟨Function.Embedding.refl E, fun _ => rfl, fun _ => rfl⟩

def SpanningEmbedding.trans {F K : Type} {H : Multigraph V F} {J : Multigraph V K}
    (f : G.SpanningEmbedding H) (g : H.SpanningEmbedding J) : G.SpanningEmbedding J :=
  ⟨f.edge.trans g.edge, fun e => (g.tail_eq (f.edge e)).trans (f.tail_eq e),
    fun e => (g.head_eq (f.edge e)).trans (f.head_eq e)⟩

/-- Add a single edge copy with distinct endpoints. -/
def addEdge (u v : V) (h : u ≠ v) : Multigraph V (Option E) where
  tail e := e.elim u G.tail
  head e := e.elim v G.head
  loopless e := by cases e with | none => exact h | some e => exact G.loopless e

def addEdgeEmbedding (u v : V) (h : u ≠ v) : G.SpanningEmbedding (G.addEdge u v h) :=
  ⟨Function.Embedding.some, fun _ => rfl, fun _ => rfl⟩

section Finite

variable [Fintype E] [DecidableEq V]

private theorem option_filter_card {α : Type} [Fintype α]
    (p : Option α → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter (fun a : α => p (some a))).card + (if p none then 1 else 0) := by
  classical
  have h₁ : (univ.filter p).eraseNone = (univ.filter (fun a : α => p (some a))) := by
    ext a
    simp
  by_cases h : p none
  · rw [if_pos h, ← h₁, card_eraseNone_of_mem (by simpa using h)]
    have hpos : 0 < (univ.filter p).card := card_pos.mpr ⟨none, by simpa using h⟩
    omega
  · rw [if_neg h, ← h₁, card_eraseNone_of_not_mem (by simpa using h), add_zero]

theorem degree_addEdge (u v : V) (h : u ≠ v) (w : V) :
    (G.addEdge u v h).degree w = G.degree w + (if u = w ∨ v = w then 1 else 0) := by
  unfold degree incidentEdges
  rw [option_filter_card]
  rfl

theorem multiplicity_addEdge (u v : V) (h : u ≠ v) (a b : V) :
    (G.addEdge u v h).multiplicity a b = G.multiplicity a b +
      (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0) := by
  unfold multiplicity edgesBetween
  rw [option_filter_card]
  rfl

theorem insideEdges_addEdge_card (u v : V) (h : u ≠ v) (S : Finset V) :
    ((G.addEdge u v h).insideEdges S).card = (G.insideEdges S).card +
      (if u ∈ S ∧ v ∈ S then 1 else 0) := by
  unfold insideEdges
  rw [option_filter_card]
  rfl

variable [Fintype V]

/-- Constraints maintained during maximal augmentation on the old vertices. -/
def FeasibleAugmentation (q μ : ℕ) : Prop :=
  G.maxDegree ≤ q ∧ G.maxMultiplicity ≤ μ ∧ G.OddCapacity q

def MaximallyAugmented (q μ : ℕ) : Prop :=
  ∀ (u v : V) (h : u ≠ v), ¬ (G.addEdge u v h).FeasibleAugmentation q μ

theorem feasible_addEdge {q μ : ℕ} (hf : G.FeasibleAugmentation q μ) {u v : V}
    (hne : u ≠ v) (hu : G.degree u < q) (hv : G.degree v < q) (hm : G.multiplicity u v < μ)
    (ht : ∀ S : Finset V, G.TightOdd q S → ¬ (u ∈ S ∧ v ∈ S)) :
    (G.addEdge u v hne).FeasibleAugmentation q μ := by
  obtain ⟨hdeg, hmul, hodd⟩ := hf
  refine ⟨((G.addEdge u v hne).maxDegree_le_iff _).mpr ?_,
    ((G.addEdge u v hne).maxMultiplicity_le_iff _).mpr ?_, ?_⟩
  · intro w
    rw [G.degree_addEdge]
    split_ifs with hw
    · rcases hw with rfl | rfl <;> omega
    · simpa using (G.degree_le_maxDegree w).trans hdeg
  · intro a b
    rw [G.multiplicity_addEdge]
    split_ifs with hw
    · rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · rw [G.multiplicity_comm]
        omega
    · simpa using (G.multiplicity_le_maxMultiplicity a b).trans hmul
  · intro S ho
    rw [G.insideEdges_addEdge_card]
    have hc := hodd S ho
    split_ifs with huv
    · obtain ⟨k, hk⟩ := ho
      have hp : q * S.card = 2 * (q * k) + q := by rw [hk, Nat.mul_add, Nat.mul_one]; ring
      have hks : q * (S.card - 1) = 2 * (q * k) := by
        rw [show S.card - 1 = 2 * k by omega]
        ring
      have hn : (G.insideEdges S).card ≠ q * k := by
        intro he
        have hslack : G.slack q S = q := by
          unfold slack
          have hh : (q : ℤ) * (S.card : ℤ) = 2 * ((q * k : ℕ) : ℤ) + (q : ℤ) := by
            exact_mod_cast hp
          rw [he, hh]
          ring
        exact ht S ⟨⟨k, hk⟩, hslack⟩ huv
      omega
    · simpa using hc

/-- Between two unsaturated vertices that share no tight odd shore, a
maximal augmentation has every permitted parallel copy already present. -/
theorem MaximallyAugmented.multiplicity_eq {q μ : ℕ} (hmax : G.MaximallyAugmented q μ)
    (hf : G.FeasibleAugmentation q μ) {u v : V}
    (hne : u ≠ v) (hu : G.degree u < q) (hv : G.degree v < q)
    (ht : ∀ S : Finset V, G.TightOdd q S → ¬ (u ∈ S ∧ v ∈ S)) :
    G.multiplicity u v = μ := by
  have hle := (G.multiplicity_le_maxMultiplicity u v).trans hf.2.1
  by_contra h
  exact hmax u v hne (G.feasible_addEdge hf hne hu hv (by omega) ht)

theorem edge_card_le_of_maxDegree_le {q : ℕ} (hq : G.maxDegree ≤ q) :
    Fintype.card E ≤ Fintype.card V * q := by
  have hsum := G.sum_degree_eq_twice_inside_add_cut (univ : Finset V)
  have hfull : G.insideEdges (univ : Finset V) = univ := by ext e; simp
  rw [hfull, card_univ] at hsum
  have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, q :=
    sum_le_sum fun v _ => (G.degree_le_maxDegree v).trans hq
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul] at hle
  omega

/-- Add edges on the same vertex type until no single edge can be added
while keeping the degree, multiplicity, and odd-capacity constraints. -/
theorem exists_maximalAugmentation {q μ : ℕ} (hf : G.FeasibleAugmentation q μ) :
    ∃ (F : Type) (fintypeF : Fintype F) (H : Multigraph V F),
      letI := fintypeF
      Nonempty (G.SpanningEmbedding H) ∧ H.FeasibleAugmentation q μ ∧ H.MaximallyAugmented q μ := by
  classical
  let P (m : ℕ) := ∃ (F : Type) (fintypeF : Fintype F) (H : Multigraph V F),
    letI := fintypeF
    Fintype.card F = m ∧ Nonempty (G.SpanningEmbedding H) ∧ H.FeasibleAugmentation q μ
  let M := Fintype.card V * q
  have h₀ : P (Fintype.card E) := ⟨E, ‹Fintype E›, G, rfl, ⟨SpanningEmbedding.refl G⟩, hf⟩
  have hb : Fintype.card E ≤ M := G.edge_card_le_of_maxDegree_le hf.1
  let m := Nat.findGreatest P M
  have hm : P m := Nat.findGreatest_spec hb h₀
  obtain ⟨F, fintypeF, H, hcard, ⟨emb⟩, hH⟩ := hm
  let _ : Fintype F := fintypeF
  refine ⟨F, fintypeF, H, ⟨emb⟩, hH, ?_⟩
  intro u v hne hadd
  let H' := H.addEdge u v hne
  have hnext : P (Fintype.card (Option F)) :=
    ⟨Option F, inferInstance, H', rfl, ⟨SpanningEmbedding.trans G emb (H.addEdgeEmbedding u v hne)⟩, hadd⟩
  have hb' : Fintype.card (Option F) ≤ M := H'.edge_card_le_of_maxDegree_le hadd.1
  have hle : Fintype.card (Option F) ≤ m := Nat.le_findGreatest hb' hnext
  rw [Fintype.card_option, hcard] at hle
  omega

end Finite

end Stiebitz.Multigraph
