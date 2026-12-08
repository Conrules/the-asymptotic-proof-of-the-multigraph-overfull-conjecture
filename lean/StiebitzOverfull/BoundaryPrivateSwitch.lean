import StiebitzOverfull.BoundaryKempe
import StiebitzOverfull.BoundaryReroute

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Multigraph V E) {q : ℕ}

private theorem onEdges_cut_card (S : Finset E) (T : Finset V) :
    ((G.onEdges S).cutEdges T).card = (S.filter (fun e => e ∈ G.cutEdges T)).card := by
  classical
  let f := Function.Embedding.subtype (fun e => e ∈ S)
  have h : ((G.onEdges S).cutEdges T).map f = S.filter (fun e => e ∈ G.cutEdges T) := by
    ext e
    constructor
    · intro he
      obtain ⟨a, ha, rfl⟩ := mem_map.mp he
      exact mem_filter.mpr ⟨a.property, G.mem_cutEdges.mpr ((G.onEdges S).mem_cutEdges.mp ha)⟩
    · intro he
      obtain ⟨hS, hT⟩ := mem_filter.mp he
      exact mem_map.mpr ⟨⟨e, hS⟩, (G.onEdges S).mem_cutEdges.mpr (G.mem_cutEdges.mp hT), rfl⟩
  rw [← h, card_map]

private theorem cut_bit_endpoints {e : E} {u v : V} (he : G.HasEndpoints u v e) (T : Finset V) :
    (if e ∈ G.cutEdges T then 1 else 0 : ZMod 2) =
      (if u ∈ T then 1 else 0 : ZMod 2) + (if v ∈ T then 1 else 0 : ZMod 2) := by
  have hcut := G.mem_cutEdges (S := T) (e := e)
  rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] at hcut <;>
    by_cases hu : u ∈ T <;> by_cases hv : v ∈ T <;> simp [hcut, hu, hv] <;> decide

/-- Swapping two incident private-end edges is a proper Kempe move, and
the parities change exactly at the two private ends. -/
theorem private_two_edge_parity_switch {colour : E → Fin q} (hc : G.ProperColoring colour)
    {a b : Fin q} (hab : a ≠ b) {e f : E} (hec : colour e = a) (hfc : colour f = b)
    {centre u v : V} (he : G.HasEndpoints centre u e) (hf : G.HasEndpoints centre v f)
    (hu : G.degree u ≤ 1) (hv : G.degree v ≤ 1) :
    ∃ colour' : E → Fin q, G.ProperColoring colour' ∧
      colour' e = b ∧ colour' f = a ∧ (∀ g, g ≠ e → g ≠ f → colour' g = colour g) ∧
      ∀ i : Fin q, ∀ T : Finset V,
        (∑ w ∈ T, G.coverBit colour' w i) + (∑ w ∈ T, G.coverBit colour w i) =
          if i = a ∨ i = b then (if u ∈ T then 1 else 0 : ZMod 2) + (if v ∈ T then 1 else 0) else 0 := by
  classical
  have hef : e ≠ f := fun h => hab (hec.symm.trans (congrArg colour h |>.trans hfc))
  let S : Finset E := {e, f}
  have hmono (g : E) (hg : g ∈ S) : G.TwoColours colour a b g := by
    have h : g = e ∨ g = f := by simpa [S] using hg
    rcases h with rfl | rfl
    · exact Or.inl hec
    · exact Or.inr hfc
  have hcentre (g : E) (hg : G.Incides centre g) (hcolour : G.TwoColours colour a b g) : g ∈ S := by
    rcases hcolour with ha | hb
    · by_cases h : g = e
      · simp [S, h]
      · exact (hc h ⟨centre, hg, he.incides_left G⟩ (ha.trans hec.symm)).elim
    · by_cases h : g = f
      · simp [S, h]
      · exact (hc h ⟨centre, hg, hf.incides_left G⟩ (hb.trans hfc.symm)).elim
  have hclosed (g : E) (hg : g ∈ S) (w : E) (ha : G.AdjacentEdges g w)
      (hcolor : G.TwoColours colour a b w) : w ∈ S := by
    obtain ⟨x, hgx, hwx⟩ := ha
    have hg' : g = e ∨ g = f := by simpa [S] using hg
    rcases hg' with hEq | hEq
    · subst g
      rcases he.of_incides G hgx with rfl | rfl
      · exact hcentre w hwx hcolor
      · have hwe : w = e := card_le_one.mp hu w (G.mem_incidentEdges.mpr hwx) e (G.mem_incidentEdges.mpr (he.incides_right G))
        simp [S, hwe]
    · subst g
      rcases hf.of_incides G hgx with rfl | rfl
      · exact hcentre w hwx hcolor
      · have hwf : w = f := card_le_one.mp hv w (G.mem_incidentEdges.mpr hwx) f (G.mem_incidentEdges.mpr (hf.incides_right G))
        simp [S, hwf]
  let colour' := G.kempeRecolour colour a b S
  have hp := G.kempeRecolour_proper hc a b S hmono hclosed
  refine ⟨colour', hp, by simp [colour', kempeRecolour, S, hec], by simp [colour', kempeRecolour, S, hfc],
    fun g h₁ h₂ => by simp [colour', kempeRecolour, S, h₁, h₂], ?_⟩
  intro i T
  by_cases hi : i = a ∨ i = b
  · rw [if_pos hi]
    have hh := G.kempe_label_parity_change hc hab hi S hmono hclosed T
    change (∑ w ∈ T, G.coverBit colour' w i) + (∑ w ∈ T, G.coverBit colour w i) = _ at hh
    rw [hh, G.onEdges_cut_card, card_filter, Nat.cast_sum]
    simp only [S, sum_insert (show e ∉ ({f} : Finset E) by simpa using hef), sum_singleton]
    push_cast
    rw [G.cut_bit_endpoints he T, G.cut_bit_endpoints hf T]
    let b₀ : ZMod 2 := if centre ∈ T then 1 else 0
    have hz : b₀ + b₀ = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    change (b₀ + _) + (b₀ + _) = _
    rw [show (b₀ + (if u ∈ T then 1 else 0)) + (b₀ + (if v ∈ T then 1 else 0)) =
      (b₀ + b₀) + ((if u ∈ T then 1 else 0) + (if v ∈ T then 1 else 0)) by ring, hz, zero_add]
  · rw [if_neg hi]
    have heq (w : V) : G.coverBit colour' w i = G.coverBit colour w i := by
      unfold coverBit
      simp [colour', G.covered_kempe_other_colour colour (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))]
    simp_rw [heq]
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

end Stiebitz.Multigraph
