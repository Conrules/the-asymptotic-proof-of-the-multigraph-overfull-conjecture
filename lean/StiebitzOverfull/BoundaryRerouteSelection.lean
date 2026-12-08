import StiebitzOverfull.BoundaryReroute
import StiebitzOverfull.RegularBalancing

/-! Choosing the third possibly incorrect colour and preserving every
unmarked colour through the initial private-edge reroutes. -/

namespace Stiebitz.Multigraph

open Finset
open scoped Classical

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E) {q : ℕ} {S : Finset E}

/-- A set of admissible colours at one endpoint of the missing copy. When an
admissible colour is already in use there, the spare belongs to the old
marked set. -/
structure ReroutePalette (C : G.ColouringOn S q) (u v : V) (marked : Finset (Fin q)) (loss : ℕ) where
  options : Finset (Fin q)
  many : q ≤ options.card + loss
  ready : ∀ i ∈ options, C.PrivateRerouteReady G u v i
  spare_marked : ∀ i ∈ options, i ∈ C.coloursAt u → ∀ j, j ∉ C.coloursAt u → j ∈ marked

/-- At a low-degree endpoint use any missing colour. -/
def ColouringOn.reroutePalette_of_few_colours (C : G.ColouringOn S q) {u v : V}
    (marked : Finset (Fin q)) {loss : ℕ} (h : (C.coloursAt u).card ≤ loss) :
    G.ReroutePalette C u v marked loss where
  options := (C.coloursAt u)ᶜ
  many := by
    rw [card_compl, Fintype.card_fin]
    omega
  ready _ hi := Or.inl (mem_compl.mp hi)
  spare_marked _ hi hp := (mem_compl.mp hi hp).elim

/-- At an exceptional endpoint every colour on a suitable private edge
can be freed by moving that edge to an old marked spare colour. -/
def ColouringOn.reroutePalette_of_private_edges (C : G.ColouringOn S q) {u v : V}
    (marked : Finset (Fin q)) {loss : ℕ} (X : Finset ↥S)
    (hX : q ≤ X.card + loss)
    (ends : ∀ f ∈ X, ∃ leaf : V, G.HasEndpoints u leaf f ∧ leaf ≠ v ∧ G.degree leaf ≤ 1)
    (spare : Fin q) (hspare : spare ∉ C.coloursAt u)
    (hmarked : ∀ j, j ∉ C.coloursAt u → j ∈ marked) :
    G.ReroutePalette C u v marked loss where
  options := X.image C.colour
  many := by
    rw [card_image_of_injOn]
    · exact hX
    · intro e he f hf h
      by_contra hne
      obtain ⟨a, ha, _, _⟩ := ends e he
      obtain ⟨b, hb, _, _⟩ := ends f hf
      exact C.proper hne ⟨u, ha.incides_left G, hb.incides_left G⟩ h
  ready i hi := by
    obtain ⟨f, hf, hcol⟩ := mem_image.mp hi
    obtain ⟨a, ha, hav, hdeg⟩ := ends f hf
    exact Or.inr ⟨f, a, ha, hav, hdeg, hcol, spare, hspare⟩
  spare_marked _ _ _ j hj := hmarked j hj

/-- The initial insertion preserves the covered vertices of every unmarked
colour. The new set of marked colours adds at most the colour of the one
inserted edge. -/
theorem initial_boundary_colouring_of_reroute_palettes (e : E)
    (C : G.ColouringOn (univ.erase e) q) (marked : Finset (Fin q)) {l r : ℕ}
    (left : G.ReroutePalette C (G.tail e) (G.head e) marked l)
    (right : G.ReroutePalette C (G.head e) (G.tail e) marked r)
    (hsize : l + r < q) (hmarked : marked.card ≤ 2) :
    ∃ d : E → Fin q, G.ProperColoring d ∧ ∃ marked' : Finset (Fin q),
      marked ⊆ marked' ∧ marked'.card ≤ 3 ∧
      ∀ i ∉ marked', ∀ v, (∃ f, G.Incides v f ∧ d f = i) ↔ i ∈ C.coloursAt v := by
  have hcommon : (left.options ∩ right.options).Nonempty := by
    by_contra h
    have hz := not_nonempty_iff_eq_empty.mp h
    have hc := card_union_add_card_inter left.options right.options
    rw [hz, card_empty, add_zero] at hc
    have hU := card_le_univ (left.options ∪ right.options)
    rw [Fintype.card_fin] at hU
    have hl := left.many
    have hr := right.many
    omega
  obtain ⟨i, hi⟩ := hcommon
  obtain ⟨hl, hr⟩ := mem_inter.mp hi
  obtain ⟨d, hd, he, sL, sR, hL, hR, hchange⟩ :=
    G.colourable_after_private_reroutes_with_spares e C i (left.ready i hl) (right.ready i hr)
  let marked' := insert i marked
  have hsL : sL ∈ marked' := hL.elim (fun h => h ▸ mem_insert_self _ _)
    (fun h => mem_insert_of_mem (left.spare_marked i hl h.1 _ h.2))
  have hsR : sR ∈ marked' := hR.elim (fun h => h ▸ mem_insert_self _ _)
    (fun h => mem_insert_of_mem (right.spare_marked i hr h.1 _ h.2))
  refine ⟨d, hd, marked', subset_insert _ _, (card_insert_le _ _).trans (by omega), ?_⟩
  intro j hj v
  have hji : j ≠ i := fun h => hj (h ▸ mem_insert_self _ _)
  constructor
  · rintro ⟨f, hf, h⟩
    have hfe : f ≠ e := fun hfe => hji (h.symm.trans (hfe ▸ he))
    let f' : ↥(univ.erase e) := ⟨f, mem_erase.mpr ⟨hfe, mem_univ _⟩⟩
    have same : d f' = C.colour f' := by
      by_contra hn
      exact (hchange f' hn).2.elim (fun hL => hj ((h.symm.trans hL) ▸ hsL))
        (fun hR => hj ((h.symm.trans hR) ▸ hsR))
    exact C.mem_coloursAt.mpr ⟨f', hf, same.symm.trans h⟩
  · intro hjv
    obtain ⟨f, hf, hc⟩ := C.mem_coloursAt.mp hjv
    have same : d f = C.colour f := by
      by_contra hn
      exact hji (hc.symm.trans (hchange f hn).1)
    exact ⟨f, hf, same.trans hc⟩



/-- A copy is eligible for the exceptional-vertex reroute if its other end
has degree at most one in the full detached boundary graph. -/
def privateAt (u : V) (f : E) : Prop :=
  ∃ leaf, G.HasEndpoints u leaf f ∧ G.degree leaf ≤ 1

/-- At a saturated endpoint, removing one copy leaves one available colour.
Only the copies which lack a private endpoint can reduce the options,
besides the removed copy itself. -/
theorem ColouringOn.reroutePalette_of_saturation (e : E)
    (C : G.ColouringOn (univ.erase e) q) {u v : V}
    (hu : G.Incides u e) (hv : G.Incides v e) (hdeg : G.degree u = q)
    (marked : Finset (Fin q)) {b : ℕ}
    (hbound : ((G.incidentEdges u).filter fun f => ¬ G.privateAt u f).card ≤ b)
    (hmarked : ∀ j, j ∉ C.coloursAt u → j ∈ marked) :
    Nonempty (G.ReroutePalette C u v marked (b + 1)) := by
  classical
  let A : Finset E := univ.erase e
  let T := (G.onEdges A).incidentEdges u
  let X := T.filter fun f : ↥A => G.privateAt u f.val
  let Y := T.filter fun f : ↥A => ¬ G.privateAt u f.val
  have hcount : T.card + 1 = q := by
    change (G.onEdges A).degree u + 1 = q
    rw [G.onEdges_degree]
    have heq : G.incidentEdges u ∩ A = (G.incidentEdges u).erase e := by
      ext f
      simp [A, and_comm]
    rw [heq, card_erase_add_one (G.mem_incidentEdges.mpr hu), ← Multigraph.degree, hdeg]
  have hY : Y.card ≤ b := by
    let incl : ↥A ↪ E := Function.Embedding.subtype _
    have hs : Y.map incl ⊆ (G.incidentEdges u).filter (fun f => ¬ G.privateAt u f) := by
      intro f hf
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hf
      obtain ⟨ht, hn⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨G.mem_incidentEdges.mpr ((G.onEdges A).mem_incidentEdges.mp ht), hn⟩
    exact (card_map _).symm.trans_le ((card_le_card hs).trans hbound)
  have hs := card_filter_add_card_filter_not (s := T) (p := fun f : ↥A => G.privateAt u f.val)
  change X.card + Y.card = T.card at hs
  have hX : q ≤ X.card + (b + 1) := by omega
  have hmiss : (C.coloursAt u)ᶜ.card = 1 := by
    rw [C.card_unused]
    change q - T.card = 1
    omega
  obtain ⟨spare, hspare⟩ := card_pos.mp (by omega : 0 < (C.coloursAt u)ᶜ.card)
  refine ⟨C.reroutePalette_of_private_edges G marked X hX ?_ spare (mem_compl.mp hspare) hmarked⟩
  intro f hf
  obtain ⟨leaf, hfend, hleaf⟩ := (mem_filter.mp hf).2
  refine ⟨leaf, hfend, ?_, hleaf⟩
  intro h
  subst leaf
  have hfe := card_le_one.mp hleaf f (G.mem_incidentEdges.mpr (hfend.incides_right G))
    e (G.mem_incidentEdges.mpr hv)
  exact (mem_erase.mp f.property).1 hfe

/-- Low-degree ends and saturated exceptional ends both admit the initial
insertion. The degree bounds use a common allowance for the original graph
with the temporary private ends. -/
theorem initial_boundary_colouring_of_endpoint_bounds (e : E)
    (C : G.ColouringOn (univ.erase e) q) (marked : Finset (Fin q)) {b : ℕ}
    (hroom : 2 * (b + 1) < q) (hmarked : marked.card ≤ 2)
    (hends : ∀ u, G.Incides u e → G.degree u ≤ b ∨
      (G.degree u = q ∧
        ((G.incidentEdges u).filter (fun f => ¬ G.privateAt u f)).card ≤ b ∧
        ∀ j, j ∉ C.coloursAt u → j ∈ marked)) :
    ∃ d : E → Fin q, G.ProperColoring d ∧ ∃ marked' : Finset (Fin q),
      marked ⊆ marked' ∧ marked'.card ≤ 3 ∧
      ∀ i ∉ marked', ∀ v, (∃ f, G.Incides v f ∧ d f = i) ↔ i ∈ C.coloursAt v := by
  have options {u v : V} (hu : G.Incides u e) (hv : G.Incides v e) :
      Nonempty (G.ReroutePalette C u v marked (b + 1)) := by
    rcases hends u hu with h | ⟨hq, hbound, hm⟩
    · have hl : (C.coloursAt u).card ≤ b + 1 := by
        rw [C.card_coloursAt]
        exact ((G.onEdges_degree_le _ u).trans h).trans (Nat.le_succ _)
      exact ⟨C.reroutePalette_of_few_colours G marked hl⟩
    · exact C.reroutePalette_of_saturation G e hu hv hq marked hbound hm
  obtain ⟨left⟩ := options (Or.inl rfl) (Or.inr rfl)
  obtain ⟨right⟩ := options (Or.inr rfl) (Or.inl rfl)
  exact G.initial_boundary_colouring_of_reroute_palettes e C marked left right (by omega) hmarked

end Stiebitz.Multigraph
