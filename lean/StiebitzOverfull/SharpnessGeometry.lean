import StiebitzOverfull.SharpnessExpansion
import StiebitzOverfull.SharpnessContraction

/-! Order, cuts and tightness of the blocks in an odd complete expansion. -/

open Finset
open scoped BigOperators

namespace Stiebitz.OddExpansion

variable {V E I : Type} {B : Multigraph V E}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
  {q : ℕ}

omit [Fintype V] [DecidableEq E] in
/-- The attachment slots exist whenever each block's order times its number of layers
    equals the degree to be attached at its original vertex. -/
noncomputable def ofSizes (hreg : B.Regular q)
    (sizes layers : V → ℕ) (hodd : ∀ v, Odd (sizes v))
    (hprod : ∀ v, sizes v * layers v = q) : OddExpansion B where
  size := sizes
  odd := hodd
  layers := layers
  route v := by
    haveI : NeZero (sizes v) := by
      obtain ⟨k, hk⟩ := hodd v
      exact ⟨by omega⟩
    apply Fintype.equivOfCardEq
    rw [Fintype.card_subtype, Fintype.card_prod, ZMod.card, Fintype.card_fin, hprod v]
    exact hreg v

variable (D : OddExpansion B)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem order_eq : D.graph.order = ∑ v : V, D.size v := by
  change Fintype.card (Sigma (fun v => ZMod (D.size v))) = _
  rw [Fintype.card_sigma]
  simp only [ZMod.card]

/-- The vertex set replacing one vertex. -/
def block (v : V) : Finset D.Vertex := univ.filter (fun x => x.1 = v)

omit [Fintype E] [DecidableEq E] in
theorem card_block (v : V) : (D.block v).card = D.size v := by
  let f : ZMod (D.size v) → D.block v := fun x => ⟨D.vertex v x, by simp [block, vertex]⟩
  have hi : Function.Injective f := by
    intro x y he
    have hh := congrArg Subtype.val he
    exact (Sigma.mk.inj hh).2.eq
  have hs : Function.Surjective f := by
    rintro ⟨⟨w, x⟩, h⟩
    have h' : w = v := (Finset.mem_filter.mp h).2
    subst w
    exact ⟨x, rfl⟩
  have hc := Fintype.card_of_bijective ⟨hi, hs⟩
  simpa only [ZMod.card, Fintype.card_coe] using hc.symm

def external : E ↪ D.Copy := ⟨Sum.inl, Sum.inl_injective⟩

omit [DecidableEq E] in
theorem cut_block (v : V) :
    D.graph.cutEdges (D.block v) = (B.incidentEdges v).map D.external := by
  ext f
  rcases f with e | ⟨w, e⟩
  · have hcross : Sum.inl e ∈ D.graph.cutEdges (D.block v) ↔
        ((B.tail e = v ∧ B.head e ≠ v) ∨ (B.tail e ≠ v ∧ B.head e = v)) := by
      simp [Multigraph.mem_cutEdges, block, graph, tail, head, vertex]
    have hmap : Sum.inl e ∈ (B.incidentEdges v).map D.external ↔ B.Incides v e := by
      simp [external]
    rw [hcross, hmap]
    unfold Multigraph.Incides
    constructor
    · rintro (⟨ht, _⟩ | ⟨_, hh⟩)
      · exact Or.inl ht
      · exact Or.inr hh
    · rintro (ht | hh)
      · exact Or.inl ⟨ht, fun h => B.loopless e (ht.trans h.symm)⟩
      · exact Or.inr ⟨fun h => B.loopless e (h.trans hh.symm), hh⟩
  · simp [Multigraph.mem_cutEdges, block, graph, tail, head, vertex, external]

theorem tight_block (C : B.TwofoldCover (I := I) q) (v : V) :
    2 * (D.graph.insideEdges (D.block v)).card = q * ((D.block v).card - 1) := by
  have hreg := (D.liftCover C).regular
  have hcount := hreg.twice_inside_add_cut D.graph (D.block v)
  rw [D.cut_block, Finset.card_map] at hcount
  change 2 * (D.graph.insideEdges (D.block v)).card + B.degree v = _ at hcount
  rw [C.regular v] at hcount
  have hc : 0 < (D.block v).card := by
    rw [D.card_block]
    obtain ⟨k, hk⟩ := D.odd v
    omega
  have hn : q * (D.block v).card = q * ((D.block v).card - 1) + q := by
    calc
      _ = q * (((D.block v).card - 1) + 1) := by congr 1; omega
      _ = _ := by simp [Nat.mul_add]
  rw [hn] at hcount
  exact Nat.add_right_cancel hcount

/-- A nonfactorizable base with a twofold cover remains nonfactorizable after expansion. -/
theorem not_edgeColorable (C : B.TwofoldCover (I := I) q) (h : ¬ B.EdgeColorable q) :
    ¬ D.graph.EdgeColorable q := by
  intro hc
  apply h
  refine Multigraph.edgeColorable_of_tight_projection D.graph Sigma.fst D.external
    (fun _ => rfl) (fun _ => rfl) (fun v => ?_) (D.tight_block C) hc
  change Odd (D.block v).card
  rw [D.card_block]
  exact D.odd v

end Stiebitz.OddExpansion

