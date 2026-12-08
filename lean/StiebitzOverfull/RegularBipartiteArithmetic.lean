import StiebitzOverfull.RegularBalancing

/-! Coverage identities for a block with two disjoint sides. -/

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Multigraph V E} {A : Finset E} {q : ℕ}

omit [Fintype V] in
theorem onEdges_degree_add_compl (G : Multigraph V E) (A : Finset E) (v : V) :
    (G.onEdges A).degree v + (G.onEdges Aᶜ).degree v = G.degree v := by
  rw [G.onEdges_degree, G.onEdges_degree, add_comm]
  rw [show G.incidentEdges v ∩ Aᶜ = G.incidentEdges v \ A by ext e; simp]
  exact Finset.card_sdiff_add_card_inter _ _

omit [Fintype V] in
theorem ColouringOn.card_unused_eq_remaining_degree_at (C : G.ColouringOn A q)
    {v : V} (hdeg : G.degree v = q) :
    (C.coloursAt v)ᶜ.card = (G.onEdges Aᶜ).degree v := by
  have h := G.onEdges_degree_add_compl A v
  rw [hdeg] at h
  rw [C.card_unused]
  omega

omit [DecidableEq E] in
/-- If every edge meeting either of two disjoint sets crosses between them,
the two sets have identical total degree. Other edges may be arbitrary. -/
theorem sum_degree_eq_of_crossing (G : Multigraph V E) (L R : Finset V) (hdis : Disjoint L R)
    (hx : ∀ e, (G.tail e ∈ L ∨ G.head e ∈ L ∨ G.tail e ∈ R ∨ G.head e ∈ R) →
      (G.tail e ∈ L ∧ G.head e ∈ R) ∨ (G.tail e ∈ R ∧ G.head e ∈ L)) :
    (∑ v ∈ L, G.degree v) = ∑ v ∈ R, G.degree v := by
  have hl (e : E) (hL : G.tail e ∈ L ∧ G.head e ∈ L) : False :=
    (hx e (Or.inl hL.1)).elim (fun h => disjoint_left.mp hdis hL.2 h.2)
      (fun h => disjoint_left.mp hdis hL.1 h.1)
  have hr (e : E) (hR : G.tail e ∈ R ∧ G.head e ∈ R) : False :=
    (hx e (Or.inr (Or.inr (Or.inl hR.1)))).elim (fun h => disjoint_left.mp hdis h.1 hR.1)
      (fun h => disjoint_left.mp hdis h.2 hR.2)
  have hinL : G.insideEdges L = ∅ := by
    ext e
    exact ⟨fun h => (hl e (G.mem_insideEdges.mp h)).elim, fun h => (notMem_empty e h).elim⟩
  have hinR : G.insideEdges R = ∅ := by
    ext e
    exact ⟨fun h => (hr e (G.mem_insideEdges.mp h)).elim, fun h => (notMem_empty e h).elim⟩
  have hcuts : G.cutEdges L = G.cutEdges R := by
    ext e
    rw [G.mem_cutEdges, G.mem_cutEdges]
    have notBoth (v : V) (h : v ∈ L) : v ∉ R := fun hr => disjoint_left.mp hdis h hr
    have notBoth' (v : V) (h : v ∈ R) : v ∉ L := fun hl => disjoint_left.mp hdis hl h
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hx e (h.elim (fun h => Or.inl h.1) (fun h => Or.inr (Or.inl h.2))) with h' | h'
      · exact Or.inr ⟨notBoth _ h'.1, h'.2⟩
      · exact Or.inl ⟨h'.1, notBoth _ h'.2⟩
    · rcases hx e (h.elim (fun h => Or.inr (Or.inr (Or.inl h.1))) (fun h => Or.inr (Or.inr (Or.inr h.2)))) with h' | h'
      · exact Or.inl ⟨h'.1, notBoth' _ h'.2⟩
      · exact Or.inr ⟨notBoth' _ h'.1, h'.2⟩
  simp only [G.sum_degree_eq_twice_inside_add_cut, hinL, hinR, hcuts, card_empty, Nat.mul_zero, Nat.zero_add]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem ColouringOn.coveredDifference_even (C : G.ColouringOn A q) (a : Fin q) {L R : Finset V}
    (hdis : Disjoint L R) (hpar : C.coveredCount a (L ∪ R) % 2 = (L ∪ R).card % 2) :
    Even ((C.coveredCount a L : ℤ) - C.coveredCount a R - ((L.card : ℤ) - R.card)) := by
  rw [C.coveredCount_union a hdis, card_union_of_disjoint hdis] at hpar
  let x : ℤ := (C.coveredCount a L : ℤ) - C.coveredCount a R - ((L.card : ℤ) - R.card)
  change Even x
  exact ⟨x / 2, by dsimp [x]; omega⟩

omit [Fintype V] in
/-- A regular vertex has one slot for each colour. When the uncoloured
copies contribute the same total degree on two shores, the required signed
coverage difference is the difference of their sizes. -/
theorem ColouringOn.sum_coveredDifference (C : G.ColouringOn A q) (L R : Finset V)
    (hL : ∀ v ∈ L, G.degree v = q) (hR : ∀ v ∈ R, G.degree v = q)
    (hcross : (∑ v ∈ L, (G.onEdges Aᶜ).degree v) = ∑ v ∈ R, (G.onEdges Aᶜ).degree v) :
    ∑ a, ((C.coveredCount a L : ℤ) - C.coveredCount a R) = (q : ℤ) * ((L.card : ℤ) - R.card) := by
  have hrow (S : Finset V) (hr : ∀ v ∈ S, G.degree v = q) :
      (∑ v ∈ S, (G.onEdges A).degree v) + (∑ v ∈ S, (G.onEdges Aᶜ).degree v) = q * S.card := by
    rw [← sum_add_distrib]
    simp_rw [G.onEdges_degree_add_compl]
    rw [sum_congr rfl hr]
    simp [Nat.mul_comm]
  have hcount (S : Finset V) :
      (∑ a, (C.coveredCount a S : ℤ)) = ((∑ v ∈ S, (G.onEdges A).degree v : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, C.sum_coveredCount]
  rw [sum_sub_distrib, hcount L, hcount R, mul_sub]
  have hL' : ((∑ v ∈ L, (G.onEdges A).degree v : ℕ) : ℤ) +
      (∑ v ∈ L, (G.onEdges Aᶜ).degree v : ℕ) = (q : ℤ) * L.card := by exact_mod_cast hrow L hL
  have hR' : ((∑ v ∈ R, (G.onEdges A).degree v : ℕ) : ℤ) +
      (∑ v ∈ R, (G.onEdges Aᶜ).degree v : ℕ) = (q : ℤ) * R.card := by exact_mod_cast hrow R hR
  rw [hcross] at hL'
  omega

end Stiebitz.Multigraph
