import StiebitzOverfull.BoundaryCutIdentity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Stiebitz

open Finset
open scoped BigOperators

section RepairSelection

variable {K I : Type} [DecidableEq I]

/-- Each negative slack of size at most two can be repaired by a single
available positive even contribution. Contributions at all other
constraints are nonnegative, so the choices can be combined. -/
theorem select_even_repairs (constraints : Finset K) (available : Finset I)
    (initial : K → ℤ) (repair : I → K → ℤ)
    (hinit : ∀ j ∈ constraints, -2 ≤ initial j)
    (hrepair : ∀ i ∈ available, ∀ j ∈ constraints, 0 ≤ repair i j ∧ Even (repair i j))
    (hfull : ∀ j ∈ constraints, 0 ≤ initial j + ∑ i ∈ available, repair i j) :
    ∃ chosen : Finset I, chosen ⊆ available ∧ chosen.card ≤ (constraints.filter (fun j => initial j < 0)).card ∧
      ∀ j ∈ constraints, 0 ≤ initial j + ∑ i ∈ chosen, repair i j := by
  classical
  let bad := constraints.filter (fun j => initial j < 0)
  have hex (j : ↥bad) : ∃ i ∈ available, 0 < repair i j := by
    obtain ⟨hj, hneg⟩ := mem_filter.mp j.property
    by_contra! hn
    have hsum : ∑ i ∈ available, repair i j ≤ 0 := Finset.sum_nonpos hn
    have hp := hfull j hj
    omega
  let f (j : ↥bad) := (hex j).choose
  have hf (j : ↥bad) := (hex j).choose_spec
  let chosen := (univ : Finset ↥bad).image f
  have hsub : chosen ⊆ available := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact (hf j).1
  refine ⟨chosen, hsub, (card_image_le (f := f)).trans (by simp [bad]), ?_⟩
  intro j hj
  by_cases h : initial j < 0
  · let j' : ↥bad := ⟨j, mem_filter.mpr ⟨hj, h⟩⟩
    have hmem : f j' ∈ chosen := mem_image.mpr ⟨j', mem_univ _, rfl⟩
    have hpos := (hf j').2
    obtain ⟨m, hm⟩ := (hrepair (f j') ((hf j').1) j hj).2
    have htwo : 2 ≤ repair (f j') j := by
      change 0 < repair (f j') j at hpos
      omega
    have hsum : repair (f j') j ≤ ∑ i ∈ chosen, repair i j :=
      single_le_sum (fun i hi => (hrepair i (hsub hi) j hj).1) hmem
    have hi := hinit j hj
    omega
  · have hsum : 0 ≤ ∑ i ∈ chosen, repair i j := sum_nonneg (fun i hi => (hrepair i (hsub hi) j hj).1)
    omega

end RepairSelection

section LabelCuts

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Representatives of the nontrivial undirected cuts of the label set.
Take the shore avoiding the anchor, and exclude the empty shore. -/
def labelCutRepresentatives (anchor : L) : Finset (Finset L) :=
  ((univ.erase anchor).powerset).erase ∅

theorem card_labelCutRepresentatives_le_fifteen (anchor : L) (h : Fintype.card L ≤ 5) :
    (labelCutRepresentatives anchor).card ≤ 15 := by
  rw [labelCutRepresentatives, card_erase_of_mem (by simp), card_powerset, card_erase_of_mem (mem_univ _), card_univ]
  have hc : Fintype.card L - 1 ≤ 4 := by omega
  have hp : 2 ^ (Fintype.card L - 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hc
  omega

theorem mem_labelCutRepresentatives_or_compl (anchor : L) (T : Finset L)
    (hne : T.Nonempty) (hproper : T ≠ univ) :
    T ∈ labelCutRepresentatives anchor ∨ Tᶜ ∈ labelCutRepresentatives anchor := by
  classical
  by_cases ha : anchor ∈ T
  · right
    apply mem_erase.mpr
    refine ⟨?_, mem_powerset.mpr ?_⟩
    · intro h
      apply hproper
      simpa using congrArg (fun s : Finset L => sᶜ) h
    · intro x hx
      apply mem_erase.mpr
      exact ⟨fun h => (mem_compl.mp hx) (h ▸ ha), mem_univ _⟩
  · left
    apply mem_erase.mpr
    refine ⟨hne.ne_empty, mem_powerset.mpr ?_⟩
    intro x hx
    exact mem_erase.mpr ⟨fun h => ha (h ▸ hx), mem_univ _⟩

end LabelCuts

namespace Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Multigraph V E)

/-- Cut slack at an actual endpoint of the marked colours. -/
def endpointCutSlack (T : Finset V) (v : V) : ℤ :=
  ((G.cutEdges T).card : ℤ) - 2 * (G.cutDegree T v : ℤ)

theorem endpointCutSlack_ge_neg_two (T : Finset V) (he : Even (G.cutEdges T).card) (v : V)
    (hv : G.cutDegree T v ≤ 3) : -2 ≤ G.endpointCutSlack T v := by
  unfold endpointCutSlack
  have hle := G.cutDegree_le_cut T v
  obtain ⟨m, hm⟩ := he
  omega

noncomputable def badCutEndpoints (T : Finset V) : Finset V := by
  classical exact univ.filter (fun v => G.endpointCutSlack T v < 0)

/-- In an even cut made from at most three colours, any offending cut has
two or four copies. There are therefore at most eight offending real
endpoints in that cut. -/
theorem badCutEndpoints_card_le_eight (T : Finset V) (he : Even (G.cutEdges T).card)
    (h3 : ∀ v, G.cutDegree T v ≤ 3) : (G.badCutEndpoints T).card ≤ 8 := by
  classical
  by_cases hsmall : (G.cutEdges T).card ≤ 4
  · let P := (G.cutEdges T).image G.tail ∪ (G.cutEdges T).image G.head
    have hsub : G.badCutEndpoints T ⊆ P := by
      intro v hv
      have hneg : G.endpointCutSlack T v < 0 := (mem_filter.mp hv).2
      unfold endpointCutSlack at hneg
      have hp : 0 < G.cutDegree T v := by omega
      obtain ⟨e, he⟩ := card_pos.mp hp
      obtain ⟨hcut, hinc⟩ := mem_filter.mp he
      rcases hinc with htail | hhead
      · exact mem_union_left _ (mem_image.mpr ⟨e, hcut, htail⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨e, hcut, hhead⟩)
    have hP : P.card ≤ (G.cutEdges T).card + (G.cutEdges T).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    exact (card_le_card hsub).trans (hP.trans (by omega))
  · have hn : G.badCutEndpoints T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hneg : G.endpointCutSlack T v < 0 := (mem_filter.mp hv).2
      unfold endpointCutSlack at hneg
      have hv := h3 v
      obtain ⟨m, hm⟩ := he
      omega
    simp [hn]

/-- A repair satisfying every forbidden-class constraint is available
using at most 120 colours, for at most fifteen relevant cuts. -/
theorem supplemental_boundary_colours {I : Type} [DecidableEq I]
    (cuts : Finset (Finset V)) (hcuts : cuts.card ≤ 15) (available : Finset I)
    (repair : I → Finset V → V → ℤ)
    (hpar : ∀ T ∈ cuts, Even (G.cutEdges T).card)
    (h3 : ∀ T ∈ cuts, ∀ v, G.cutDegree T v ≤ 3)
    (hrepair : ∀ i ∈ available, ∀ T ∈ cuts, ∀ v, 0 ≤ repair i T v ∧ Even (repair i T v))
    (hfull : ∀ T ∈ cuts, ∀ v, 0 ≤ G.endpointCutSlack T v + ∑ i ∈ available, repair i T v) :
    ∃ chosen : Finset I, chosen ⊆ available ∧ chosen.card ≤ 120 ∧
      ∀ T ∈ cuts, ∀ v, 0 ≤ G.endpointCutSlack T v + ∑ i ∈ chosen, repair i T v := by
  classical
  let P := cuts ×ˢ (univ : Finset V)
  let initial (j : Finset V × V) := G.endpointCutSlack j.1 j.2
  let add (i : I) (j : Finset V × V) := repair i j.1 j.2
  have hp₀ (j : Finset V × V) (hj : j ∈ P) : -2 ≤ initial j := by
    have hT := (mem_product.mp hj).1
    exact G.endpointCutSlack_ge_neg_two j.1 (hpar _ hT) j.2 (h3 _ hT _)
  have hp₁ (i : I) (hi : i ∈ available) (j : Finset V × V) (hj : j ∈ P) : 0 ≤ add i j ∧ Even (add i j) :=
    hrepair i hi _ (mem_product.mp hj).1 _
  have hp₂ (j : Finset V × V) (hj : j ∈ P) : 0 ≤ initial j + ∑ i ∈ available, add i j :=
    hfull _ (mem_product.mp hj).1 _
  obtain ⟨chosen, hsub, hsize, hgood⟩ := select_even_repairs P available initial add hp₀ hp₁ hp₂
  have hsplit : P.filter (fun j => initial j < 0) =
      cuts.biUnion (fun T => (G.badCutEndpoints T).image (Prod.mk T)) := by
    ext j
    obtain ⟨T, v⟩ := j
    simp [P, initial, badCutEndpoints]
  rw [hsplit] at hsize
  have hbound : (cuts.biUnion (fun T => (G.badCutEndpoints T).image (Prod.mk T))).card ≤ cuts.card * 8 := by
    apply card_biUnion_le_card_mul
    intro T hT
    exact card_image_le.trans (G.badCutEndpoints_card_le_eight T (hpar _ hT) (h3 _ hT))
  exact ⟨chosen, hsub, (hsize.trans hbound).trans (by omega),
    fun T hT v => hgood (T, v) (mem_product.mpr ⟨hT, mem_univ _⟩)⟩

end Multigraph

end Stiebitz
