import StiebitzOverfull.BoundaryInitialParity
import Upstream.BoundarySwitchProof

/-! Parity transfer from the initial colouring to the labelled detached boundary. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (G : Multigraph V E) {q k : ℕ} {A : Finset E}
variable (labels : V → Option (Fin k))
variable (D : Finset ↥(G.boundaryCopies labels)) (anchor : Fin k)

set_option maxHeartbeats 700000 in
/-- The initial and final colour-cover parities agree as long as the chosen
colour keeps its edge copies through restriction and detachment. -/
theorem boundaryDetach_parity_from_initial
    (hubs : ∀ e ∈ D, ∃ u j, labels u = none ∧ (G.boundaryGraph labels).BoundaryLink labels u j e)
    (C : G.ColouringOn A q)
    (c : ↥(G.boundaryCopies labels) → Fin q)
    (hc : ((G.boundaryGraph labels).privatizeEnds ((G.boundaryGraph labels).boundaryDetachSide labels D)).ProperColoring c)
    (a : Fin q)
    (hkeep : ∀ f : ↥(G.boundaryCopies labels), c f = a ↔ ∃ h : f.val ∈ A, C.colour ⟨f.val, h⟩ = a)
    (i : Fin k) :
    let H := (G.boundaryGraph labels).privatizeEnds ((G.boundaryGraph labels).boundaryDetachSide labels D)
    let lab := (G.boundaryGraph labels).boundaryBalanceLabels labels D anchor
    H.boundaryCoverCount lab c a i % 2 = C.coveredCount a (labelledBlock labels i) % 2 := by
  let J := G.boundaryGraph labels
  let H := J.privatizeEnds (J.boundaryDetachSide labels D)
  let lab := J.boundaryBalanceLabels labels D anchor
  let c' : H.ColouringOn univ q := ⟨fun f => c f.val, (H.onEdgesEmbedding univ).properColoring hc⟩
  let T := labelledBlock lab i
  have hcut (f : ↥(G.boundaryCopies labels)) : f ∈ H.cutEdges T ↔ f.val ∈ G.cutEdges (labelledBlock labels i) := by
    have h : lab (H.tail f) = labels (G.tail f.val) ∧ lab (H.head f) = labels (G.head f.val) :=
      J.boundaryDetach_endpoint_labels labels D anchor hubs f
    simp only [H.mem_cutEdges, G.mem_cutEdges, T, labelledBlock, mem_filter, mem_univ, true_and]
    change lab (H.tail f) = some i ∧ lab (H.head f) ≠ some i ∨
      lab (H.tail f) ≠ some i ∧ lab (H.head f) = some i ↔ _
    rw [h.1, h.2]
  have hcover (e : E) (he : e ∈ G.cutEdges (labelledBlock labels i)) :
      ∃ f : ↥(G.boundaryCopies labels), f.val = e := by
    have hs := G.cut_subset_boundaryCopies labels (labelledBlock labels i) (by
      intro u v j hu hv
      simp only [labelledBlock, mem_filter, mem_univ, true_and, hu, hv])
    exact ⟨⟨e, hs he⟩, rfl⟩
  have hcl (f : ↥(G.boundaryCopies labels)) :
      (∃ h : f ∈ (univ : Finset ↥(G.boundaryCopies labels)), c'.colour ⟨f, h⟩ = a) ↔
        ∃ h : f.val ∈ A, C.colour ⟨f.val, h⟩ = a := by
    rw [← hkeep f]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_univ _, h⟩⟩
  have hp := C.covered_parity_of_cut_transfer c' (Function.Embedding.subtype _)
    (labelledBlock labels i) T a hcut hcover hcl
  have heq : H.boundaryCoverCount lab c a i = c'.coveredCount a T := by
    unfold boundaryCoverCount ColouringOn.coveredCount T
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, ColouringOn.mem_coloursAt]
    constructor
    · rintro ⟨hv, f, hf, hcf⟩
      exact ⟨mem_filter.mpr ⟨mem_univ _, hv⟩, ⟨f, mem_univ _⟩, hf, hcf⟩
    · rintro ⟨hv, f, hf, hcf⟩
      exact ⟨(mem_filter.mp hv).2, f.val, hf, hcf⟩
  change H.boundaryCoverCount lab c a i % 2 = _
  rw [heq]
  exact hp


/-- An initial target parity persists for every unmarked colour, from the
full private-leaf graph through restriction and detachment. -/
theorem boundaryDetach_targets_from_initial
    (hubs : ∀ e ∈ D, ∃ u j, labels u = none ∧ (G.boundaryGraph labels).BoundaryLink labels u j e)
    (C : G.ColouringOn A q) (c : ↥(G.boundaryCopies labels) → Fin q)
    (hc : ((G.boundaryGraph labels).privatizeEnds ((G.boundaryGraph labels).boundaryDetachSide labels D)).ProperColoring c)
    (marked : Finset (Fin q)) (target : Fin k → ℕ)
    (hkeep : ∀ a ∉ marked, ∀ f : ↥(G.boundaryCopies labels),
      c f = a ↔ ∃ h : f.val ∈ A, C.colour ⟨f.val, h⟩ = a)
    (hprior : ∀ a ∉ marked, ∀ i, C.coveredCount a (labelledBlock labels i) % 2 = target i % 2) :
    let H := (G.boundaryGraph labels).privatizeEnds ((G.boundaryGraph labels).boundaryDetachSide labels D)
    let lab := (G.boundaryGraph labels).boundaryBalanceLabels labels D anchor
    ∀ a ∉ marked, ∀ i, H.boundaryCoverCount lab c a i % 2 = target i % 2 := by
  dsimp only
  intro a ha i
  exact (G.boundaryDetach_parity_from_initial labels D anchor hubs C c hc a (hkeep a ha) i).trans
    (hprior a ha i)

end Stiebitz.Multigraph
