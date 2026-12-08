import StiebitzOverfull.BoundaryRepair
import StiebitzOverfull.AxiomAudit
import Overfull.V64BoundaryFiveLabels
import Overfull.V64BoundaryCompletionSelectedCircuits

/-! The compatible circuit theorem applies to literal boundary edge copies.
Each forbidden port is an actual endpoint before contraction. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

open Overfull ContractCircuit

variable {V E L : Type} (G : Multigraph V E)

/-- Pass from an actual multigraph to its contracted labels, remembering the
original endpoint of each incidence as its forbidden port. -/
def boundaryCircuitSystem (label : V → L) : System L V E where
  left e := (label (G.tail e), G.tail e)
  right e := (label (G.head e), G.head e)

theorem boundaryCircuit_hits (label : V → L) (v : V) (e : E) :
    ColorCircuits.Hits (G.boundaryCircuitSystem label) (label v, v) e ↔ G.Incides v e := by
  unfold ColorCircuits.Hits boundaryCircuitSystem Incides
  simp only [Prod.mk.injEq]
  constructor
  · exact Or.imp And.right And.right
  · exact Or.imp (fun h => ⟨congrArg label h, h⟩) (fun h => ⟨congrArg label h, h⟩)

theorem boundaryCircuit_hits_incides (label : V → L) (p : L × V) (e : E) :
    ColorCircuits.Hits (G.boundaryCircuitSystem label) p e → G.Incides p.2 e := by
  unfold ColorCircuits.Hits boundaryCircuitSystem Incides
  exact Or.imp (congrArg Prod.snd) (congrArg Prod.snd)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The slack used by the upstream circuit theorem is exactly actual-cut
size minus twice the number of marked copies in the cut. -/
theorem boundaryCircuit_slack (label : V → L) (copies : Finset E) (side : L → Bool) (mark : E → Bool) :
    slack (G.boundaryCircuitSystem label) copies.val side mark =
      (((G.cutEdges (univ.filter (fun v => side (label v) = true))) ∩ copies).card : ℤ) -
      2 * (((G.cutEdges (univ.filter (fun v => side (label v) = true))) ∩ copies).filter
        (fun e => mark e = true)).card := by
  classical
  let T : Finset V := univ.filter (fun v => side (label v) = true)
  have hit (e : E) : e ∈ G.cutEdges T ↔ side (label (G.tail e)) ≠ side (label (G.head e)) := by
    rw [G.mem_cutEdges]
    cases he : side (label (G.tail e)) <;> cases hf : side (label (G.head e)) <;> simp [T, he, hf]
  have set_eq : G.cutEdges T ∩ copies = copies.filter (fun e => e ∈ G.cutEdges T) := by
    ext e
    simp [and_comm]
  change (∑ e ∈ copies, score (side (label (G.tail e))) (side (label (G.head e))) (mark e)) =
    (((G.cutEdges T) ∩ copies).card : ℤ) - 2 * (((G.cutEdges T) ∩ copies).filter _).card
  rw [set_eq, Finset.filter_filter, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hx : side (label (G.tail e)) = side (label (G.head e))
  · simp [score, hx, hit]
  · cases mark e <;> simp [score, hx, hit]

/-- The cut constraints give an admissible, even quotient on the supported
labels. This allows both auxiliary and real incidences. -/
theorem boundaryCircuit_instance [Fintype L] (label : V → L) (copies : Finset E)
    (cross : ∀ e ∈ copies, label (G.tail e) ≠ label (G.head e))
    (even : ∀ T : Finset L, Even
      ((G.cutEdges (univ.filter (fun v => label v ∈ T))) ∩ copies).card)
    (ports : ∀ (T : Finset L) (v : V),
      2 * (((G.cutEdges (univ.filter (fun w => label w ∈ T))) ∩ copies).filter (G.Incides v)).card ≤
        ((G.cutEdges (univ.filter (fun w => label w ∈ T))) ∩ copies).card) :
    FourContract.Instance (G.boundaryCircuitSystem label) copies (univ : Finset L) := by
  classical
  constructor
  · exact fun _ _ => ⟨mem_univ _, mem_univ _⟩
  · exact cross
  · intro side
    simp only [G.boundaryCircuit_slack, Bool.false_eq_true, filter_false, card_empty, Nat.cast_zero,
      mul_zero, sub_zero]
    obtain ⟨m, hm⟩ := even (univ.filter (fun i => side i = true))
    exact ⟨(m : ℤ), by exact_mod_cast (by simpa only [mem_filter, mem_univ, true_and] using hm)⟩
  · intro side p
    rw [G.boundaryCircuit_slack]
    let T : Finset L := univ.filter (fun i => side i = true)
    have h := ports T p.2
    simp only [T, mem_filter, mem_univ, true_and] at h
    have hi : (((G.cutEdges (univ.filter (fun v => side (label v) = true))) ∩ copies).filter
        (fun e => portMark (G.boundaryCircuitSystem label) p e = true)).card ≤
        (((G.cutEdges (univ.filter (fun v => side (label v) = true))) ∩ copies).filter
          (G.Incides p.2)).card := by
      apply card_le_card
      intro e he
      obtain ⟨he, hmark⟩ := mem_filter.mp he
      apply mem_filter.mpr
      refine ⟨he, G.boundaryCircuit_hits_incides label p e ?_⟩
      simpa [portMark, ColorCircuits.Hits] using hmark
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.mul_le_mul_left 2 hi).trans h)

variable [Fintype L]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The general five-label conclusion gives an exact decomposition plus
its possible exceptional remainder for the actual boundary copies. -/
theorem boundaryCircuit_decompose (label : V → L) (copies : Finset E)
    (hsmall : Fintype.card L ≤ 5)
    (hinst : FourContract.Instance (G.boundaryCircuitSystem label) copies (univ : Finset L)) :
    ∃ (circuits : List (Circuit (G.boundaryCircuitSystem label))) (residual : Finset E),
      (circuits.map Circuit.edges).sum + residual.val = copies.val ∧
      (residual = ∅ ∨ FiveActual.ExceptionalOn (G.boundaryCircuitSystem label) univ residual) :=
  FiveActual.at_most_five_labels _ copies univ (by simpa using hsmall) hinst

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In the basic boundary lemma the leaf label remains unmerged. Each of its
ports meets only one other label (a single leaf, or an auxiliary type).
This excludes the five-label exception. -/
theorem boundaryCircuit_decomposes_of_single_neighbour (label : V → L) (copies : Finset E)
    (hsmall : Fintype.card L ≤ 5)
    (hinst : FourContract.Instance (G.boundaryCircuitSystem label) copies (univ : Finset L))
    (leaf : L)
    (hports : ∀ u v w e f, label u = leaf → e ∈ copies → f ∈ copies →
      G.HasEndpoints u v e → G.HasEndpoints u w f → label v = label w) :
    HasDecomposition (G.boundaryCircuitSystem label) copies.val := by
  classical
  by_contra hn
  obtain ⟨_, hex⟩ := Overfull.V64.fiveLabelAlternative (G.boundaryCircuitSystem label)
    copies.val univ (by simpa using hsmall) hinst.supported hinst.loopless hinst.even hinst.admissible hn
  obtain ⟨p, _, ⟨j, k, hne, hj, hk⟩, _⟩ := hex leaf (mem_univ _)
  have other {a : L} (h : Overfull.V64.Forbidden.Reaches (G.boundaryCircuitSystem label) copies.val
      leaf (fun u : V => u = p) a) :
      ∃ e ∈ copies, ∃ u : V, G.HasEndpoints p u e ∧ label p = leaf ∧ label u = a := by
    obtain ⟨e, he, hl | hr⟩ := h
    · obtain ⟨hl₁, hl₂, hr₁⟩ := hl
      change G.tail e = p at hl₂
      exact ⟨e, he, G.head e, Or.inl ⟨hl₂, rfl⟩, hl₂ ▸ hl₁, hr₁⟩
    · obtain ⟨hr₁, hr₂, hl₁⟩ := hr
      change G.head e = p at hr₂
      exact ⟨e, he, G.tail e, Or.inr ⟨rfl, hr₂⟩, hr₂ ▸ hr₁, hl₁⟩
  obtain ⟨e, he, u, hu, hleaf, hlu⟩ := other hj
  obtain ⟨f, hf, v, hv, _, hlv⟩ := other hk
  exact hne (hlu.symm.trans ((hports p u v e f hleaf he hf hu hv).trans hlv))

#audit_mathlib_axioms boundaryCircuit_decompose
#audit_mathlib_axioms boundaryCircuit_decomposes_of_single_neighbour

end Stiebitz.Multigraph
