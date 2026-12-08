import StiebitzOverfull.RegularProof
import Tablet.MaximumDegree
import Tablet.DensityCeil
import Tablet.ChromaticIndexSpec

/-!
Bridge to Trellis's Goldberg–Seymour formalization, upstream revision
`88d98c1d1a59d1f1bf7c4eb58e73f3945f6daf12`. The vertex and edge-copy types
are unchanged. This module imports only the upstream definitions and the
chromatic-index specification. `Upstream.GoldbergSeymourProof` imports the
independently proved root theorem.
-/

open scoped Sym2
open Finset

namespace Stiebitz

variable {V E : Type}

/-- Send the two ordered endpoints to the unordered endpoint pair on the same copy. -/
def Multigraph.toTablet (G : Multigraph V E) : LooplessMultigraph V E where
  ends e := s(G.tail e, G.head e)
  loopless e v := by
    intro hov
    rcases Sym2.eq_iff.mp hov with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
      exact G.loopless e (ht.trans hh.symm)

theorem Multigraph.toTablet_incident (G : Multigraph V E) (v : V) (e : E) :
    Incident G.toTablet v e ↔ G.Incides v e := by
  unfold Incident Multigraph.Incides Multigraph.toTablet
  rw [Sym2.mem_iff]
  exact or_congr eq_comm eq_comm

theorem Multigraph.toTablet_adjacent (G : Multigraph V E) (e f : E) :
    _root_.AdjacentEdges G.toTablet e f ↔ G.AdjacentEdges e f := by
  simp only [_root_.AdjacentEdges, Multigraph.AdjacentEdges, G.toTablet_incident]

theorem Multigraph.toTablet_colouring (G : Multigraph V E) (q : ℕ) :
    HasKEdgeColoring G.toTablet q ↔ G.EdgeColorable q := by
  classical
  constructor
  · rintro ⟨f, hf, hfull⟩
    choose c hc using hfull
    refine ⟨c, ?_⟩
    intro e d hne hadj heq
    exact hf hne ((G.toTablet_adjacent e d).mpr hadj) (hc e) (heq ▸ hc d)
  · rintro ⟨c, hc⟩
    refine ⟨fun e => some (c e), ?_, fun e => ⟨c e, rfl⟩⟩
    intro e d i hne hadj he hd
    exact hc hne ((G.toTablet_adjacent e d).mp hadj) ((Option.some.inj he).trans (Option.some.inj hd).symm)

variable [Fintype V] [DecidableEq V] [Fintype E]

theorem Multigraph.toTablet_degree (G : Multigraph V E) (v : V) :
    Degree G.toTablet v = G.degree v := by
  unfold Degree Multigraph.degree Multigraph.incidentEdges
  congr 1
  ext e
  simp only [Finset.mem_filter, G.toTablet_incident]

theorem Multigraph.toTablet_insideEdges (G : Multigraph V E) (S : Finset V) :
    InternalEdges G.toTablet S = G.insideEdges S := by
  ext e
  simp only [InternalEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    G.toTablet_incident, G.mem_insideEdges]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
  · rintro ⟨ht, hh⟩ v (rfl | rfl) <;> assumption

theorem Multigraph.toTablet_maxDegree_le (G : Multigraph V E) {q : ℕ} (h : G.maxDegree ≤ q) :
    MaximumDegree G.toTablet ≤ q := by
  classical
  unfold MaximumDegree
  apply Finset.max'_le
  intro d hd
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact Nat.zero_le q
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hd
    rw [G.toTablet_degree]
    exact (G.degree_le_maxDegree v).trans h

theorem Multigraph.toTablet_densityCeil_le (G : Multigraph V E) {q : ℕ} (h : G.OddCapacity q) :
    DensityCeil G.toTablet ≤ q := by
  classical
  rw [DensityCeil, Nat.ceil_le]
  unfold Density
  apply Finset.max'_le
  intro d hd
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact Nat.cast_nonneg q
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    have hs : EligibleOddSet S := (Finset.mem_filter.mp hS).2
    obtain ⟨hl, ho⟩ := hs
    rw [DensityValue, G.toTablet_insideEdges]
    have hp : (0 : ℚ) < (S.card : ℚ) - 1 := by
      have hl' : (3 : ℚ) ≤ S.card := by exact_mod_cast hl
      linarith
    apply (div_le_iff₀ hp).mpr
    have hcap := h S ho
    have hspos : 1 ≤ S.card := by omega
    exact_mod_cast hcap

/-- The exact consequence imported by the large-order paper, using the same
    finite objects and colour budget as the local definitions. -/
theorem goldbergSeymour_from_tablet
    (source : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
      (G : LooplessMultigraph V E), ChromaticIndex G ≤ max (MaximumDegree G + 1) (DensityCeil G)) :
    GoldbergSeymourBound := by
  classical
  intro V E _ _ _ G q hd hcapacity
  have hΔ := G.toTablet_maxDegree_le hd
  have hρ := G.toTablet_densityCeil_le hcapacity
  have hQ : ChromaticIndex G.toTablet ≤ q + 1 :=
    (source G.toTablet).trans (max_le (Nat.add_le_add_right hΔ 1) (hρ.trans (Nat.le_succ q)))
  have hcol := (G.toTablet_colouring _).mp (ChromaticIndexSpec G.toTablet).1
  exact hcol.mono G hQ

end Stiebitz
