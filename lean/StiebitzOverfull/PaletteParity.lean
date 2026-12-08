import StiebitzOverfull.Palette

/-! Parity and bipartite balance of the palettes in §3. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [DecidableEq V] (G : Multigraph V E) {q : ℕ} {S : Finset E}
variable {G}

/-- The spanning multigraph of copies with one fixed colour in a partial colouring. -/
def ColouringOn.colourGraph (C : G.ColouringOn S q) (i : Fin q) :
    Multigraph V ↥(univ.filter (fun e : ↥S => C.colour e = i)) :=
  (G.onEdges S).onEdges (univ.filter fun e => C.colour e = i)

theorem ColouringOn.degree_colourGraph (C : G.ColouringOn S q) (i : Fin q) (v : V) :
    (C.colourGraph i).degree v = if i ∈ C.coloursAt v then 1 else 0 := by
  classical
  rw [ColouringOn.colourGraph, (G.onEdges S).onEdges_degree]
  let A := (G.onEdges S).incidentEdges v ∩ univ.filter (fun e : ↥S => C.colour e = i)
  change A.card = _
  have ha (e : ↥S) : e ∈ A ↔ G.Incides v e ∧ C.colour e = i := by
    simp [A]
  have hone : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨he, hce⟩ := (ha e).mp he
    obtain ⟨hf, hcf⟩ := (ha f).mp hf
    by_contra hne
    exact C.proper hne ⟨v, he, hf⟩ (hce.trans hcf.symm)
  by_cases hi : i ∈ C.coloursAt v
  · rw [if_pos hi]
    obtain ⟨e, hev, hei⟩ := C.mem_coloursAt.mp hi
    have hpos := Finset.card_pos.mpr ⟨e, (ha e).mpr ⟨hev, hei⟩⟩
    omega
  · rw [if_neg hi]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hi (C.mem_coloursAt.mpr ⟨e, (ha e).mp he⟩)

variable [Fintype V]

/-- The colour coverage count on a shore is twice the monochromatic inside count
    plus the monochromatic cut count. -/
theorem ColouringOn.card_covered (C : G.ColouringOn S q) (i : Fin q) (A : Finset V) :
    (A.filter fun v => i ∈ C.coloursAt v).card =
    2 * ((C.colourGraph i).insideEdges A).card + ((C.colourGraph i).cutEdges A).card := by
  rw [← (C.colourGraph i).sum_degree_eq_twice_inside_add_cut A, Finset.card_filter]
  simp_rw [C.degree_colourGraph]

theorem ColouringOn.even_card_covered (C : G.ColouringOn S q) (i : Fin q) :
    Even ((univ : Finset V).filter fun v => i ∈ C.coloursAt v).card := by
  rw [C.card_covered]
  have hzero : (C.colourGraph i).cutEdges univ = ∅ := by
    ext e
    simp only [(C.colourGraph i).mem_cutEdges, Finset.mem_univ, not_true_eq_false,
      and_false, false_and, or_self, Finset.notMem_empty]
  rw [hzero, Finset.card_empty, Nat.add_zero]
  refine ⟨((C.colourGraph i).insideEdges univ).card, ?_⟩
  omega

/-- After a proper colouring covers every vertex outside the reserved block in
    colour `i`, the number of occurrences of `i` in the unused palettes of the block
    is even. The assumption of even ambient order is essential here. -/
theorem ColouringOn.even_card_missing_inside (C : G.ColouringOn S q) (i : Fin q)
    (A : Finset V) (heven : Even G.order) (hsat : ∀ v ∉ A, i ∈ C.coloursAt v) :
    Even (A.filter fun v => i ∉ C.coloursAt v).card := by
  have heq : (A.filter fun v => i ∉ C.coloursAt v) = (univ.filter fun v => i ∉ C.coloursAt v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun hm => ⟨by by_contra ha; exact hm (hsat v ha), hm⟩⟩
  rw [heq]
  have hcount := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (p := fun v => i ∈ C.coloursAt v)
  rw [Finset.card_univ] at hcount
  obtain ⟨k, hk⟩ := C.even_card_covered i
  obtain ⟨l, hl⟩ := heven
  change Fintype.card V = l + l at hl
  refine ⟨l - k, ?_⟩
  omega

/-- A colour class crossing a fixed bipartition covers equally many vertices
    on its two sides. -/
theorem ColouringOn.card_covered_bipartite (C : G.ColouringOn S q) (i : Fin q) (A : Finset V)
    (hcross : ∀ e : ↥S, C.colour e = i →
      (G.tail e ∈ A ∧ G.head e ∉ A) ∨ (G.tail e ∉ A ∧ G.head e ∈ A)) :
    (A.filter fun v => i ∈ C.coloursAt v).card = (Aᶜ.filter fun v => i ∈ C.coloursAt v).card := by
  rw [C.card_covered, C.card_covered, (C.colourGraph i).cutEdges_compl]
  have hint (e : ↥(univ.filter fun e : ↥S => C.colour e = i)) :=
    hcross e.val (Finset.mem_filter.mp e.property).2
  have hzero : (C.colourGraph i).insideEdges A = ∅ := by
    ext e
    simp only [(C.colourGraph i).mem_insideEdges, Finset.notMem_empty, iff_false]
    change ¬ (G.tail e.val.val ∈ A ∧ G.head e.val.val ∈ A)
    exact fun ⟨ht, hh⟩ => (hint e).elim (fun h => h.2 hh) (fun h => h.1 ht)
  have hzero' : (C.colourGraph i).insideEdges Aᶜ = ∅ := by
    ext e
    simp only [(C.colourGraph i).mem_insideEdges, Finset.mem_compl, Finset.notMem_empty, iff_false]
    change ¬ (G.tail e.val.val ∉ A ∧ G.head e.val.val ∉ A)
    exact fun ⟨ht, hh⟩ => (hint e).elim (fun h => ht h.1) (fun h => hh h.2)
  rw [hzero, hzero']

end Stiebitz.Multigraph
