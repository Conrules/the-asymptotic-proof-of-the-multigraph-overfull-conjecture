import StiebitzOverfull.PaletteLayers
import StiebitzOverfull.AxiomAudit

/-! Merge the recoloured selected copies with the untouched colour classes
and identify the graph of selected copies exactly. -/

open Finset
open scoped Classical

namespace Stiebitz.Multigraph

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Multigraph V E}

/-- Lift a selected-palette colouring back to the full palette and merge
with the unchanged crossing copies. The selected-colour filter is exactly
the original selected inventory. -/
theorem boundary_merge_selected_colours {q r : ℕ} {A B : Finset E}
    (C : G.ColouringOn A r) (D : G.ColouringOn B q)
    (bucket : Fin r ↪ Fin q) (hdis : Disjoint A B)
    (off : ∀ e : ↥B, D.colour e ∉ (univ : Finset (Fin r)).map bucket) :
    ∃ W : G.ColouringOn (A ∪ B) q,
      (∀ e : ↥A, W.colour ⟨e, mem_union_left _ e.property⟩ = bucket (C.colour e)) ∧
      (∀ e : ↥B, W.colour ⟨e, mem_union_right _ e.property⟩ = D.colour e) ∧
      ((A ∪ B).filter (fun e => ∃ he : e ∈ A ∪ B,
        W.colour ⟨e, he⟩ ∈ (univ : Finset (Fin r)).map bucket)) = A := by
  let C' := C.useBucket bucket
  have hpal (v : V) : Disjoint (C'.coloursAt v) (D.coloursAt v) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨e, _, hcol⟩ := D.mem_coloursAt.mp hj
    have hOn : i ∈ (univ : Finset (Fin r)).map bucket := by
      rw [C.coloursAt_useBucket] at hi
      exact map_subset_map.mpr (subset_univ _) hi
    exact off e (hcol.symm ▸ hOn)
  let W := C'.merge D hdis hpal
  have hLeft (e : ↥A) : W.colour ⟨e, mem_union_left _ e.property⟩ = bucket (C.colour e) :=
    C'.merge_colour_left D hdis hpal e
  have hRight (e : ↥B) : W.colour ⟨e, mem_union_right _ e.property⟩ = D.colour e :=
    C'.merge_colour_right D hdis hpal e
  refine ⟨W, hLeft, hRight, ?_⟩
  ext e
  simp only [mem_filter]
  constructor
  · intro h
    rcases mem_union.mp h.1 with ha | hb
    · exact ha
    · obtain ⟨_, hcol⟩ := h.2
      exact (off ⟨e, hb⟩ ((hRight ⟨e, hb⟩) ▸ hcol)).elim
  · intro ha
    exact ⟨mem_union_left _ ha, mem_union_left _ ha,
      (hLeft ⟨e, ha⟩).symm ▸ mem_map_of_mem _ (mem_univ _)⟩

#audit_mathlib_axioms boundary_merge_selected_colours

end Stiebitz.Multigraph
