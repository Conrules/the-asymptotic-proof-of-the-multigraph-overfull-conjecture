import StiebitzOverfull.SharpnessGeometry

/-! Edge-multiplicity bounds for the complete-block expansions. -/

open Finset
open scoped Classical

namespace Stiebitz.OddExpansion

variable {V E : Type} {B : Multigraph V E}
  [Fintype V] [DecidableEq V] [Fintype E] (D : OddExpansion B)

private abbrev Between (x y : D.Vertex) := {f : D.Copy // D.graph.HasEndpoints x y f}

private theorem card_between (x y : D.Vertex) :
    Fintype.card (D.Between x y) = D.graph.multiplicity x y :=
  Fintype.card_subtype (D.graph.HasEndpoints x y)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem external_of_across {x y : D.Vertex} (hxy : x.1 ≠ y.1)
    (f : D.Between x y) :
    ∃ e : E, f.val = Sum.inl e ∧ B.HasEndpoints x.1 y.1 e := by
  rcases f with ⟨e | ⟨v, e⟩, hf⟩
  · refine ⟨e, rfl, ?_⟩
    exact hf.imp
      (fun h => ⟨congrArg Sigma.fst h.1, congrArg Sigma.fst h.2⟩)
      (fun h => ⟨congrArg Sigma.fst h.1, congrArg Sigma.fst h.2⟩)
  · exfalso
    apply hxy
    rcases hf with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact (show v = x.1 from congrArg Sigma.fst ht).symm.trans
        (show v = y.1 from congrArg Sigma.fst hh)
    · exact (show v = x.1 from congrArg Sigma.fst hh).symm.trans
        (show v = y.1 from congrArg Sigma.fst ht)

/-- Copies between two distinct blocks inject to the original parallel copies. -/
theorem multiplicity_across_le_base {x y : D.Vertex} (hxy : x.1 ≠ y.1) :
    D.graph.multiplicity x y ≤ B.multiplicity x.1 y.1 := by
  classical
  let f : D.Between x y → {e : E // B.HasEndpoints x.1 y.1 e} := fun z =>
    ⟨Classical.choose (D.external_of_across hxy z),
      (Classical.choose_spec (D.external_of_across hxy z)).2⟩
  have hi : Function.Injective f := by
    intro z w he
    have hz := (Classical.choose_spec (D.external_of_across hxy z)).1
    have hw := (Classical.choose_spec (D.external_of_across hxy w)).1
    apply Subtype.ext
    exact hz.trans ((congrArg Sum.inl (congrArg Subtype.val he)).trans hw.symm)
  have hcard := Fintype.card_le_of_injective f hi
  rw [D.card_between, Fintype.card_subtype] at hcard
  exact hcard

/-- At a specified vertex, all external copies use distinct slots over that vertex. -/
theorem multiplicity_across_le_layers {x y : D.Vertex} (hxy : x.1 ≠ y.1) :
    D.graph.multiplicity x y ≤ D.layers x.1 := by
  classical
  let e (z : D.Between x y) := Classical.choose (D.external_of_across hxy z)
  have he (z : D.Between x y) : z.val = Sum.inl (e z) :=
    (Classical.choose_spec (D.external_of_across hxy z)).1
  have hi (z : D.Between x y) : B.Incides x.1 (e z) := by
    rcases (Classical.choose_spec (D.external_of_across hxy z)).2 with hp | hp
    · exact Or.inl hp.1
    · exact Or.inr hp.2
  let p (z : D.Between x y) := D.route x.1 ⟨e z, hi z⟩
  have hx (z : D.Between x y) : (p z).1 = x.2 := by
    have hinc : D.graph.Incides x (Sum.inl (e z)) := by
      rw [← he z]
      exact z.property.imp And.left And.right
    obtain ⟨h, hh⟩ := (D.incides_external x.1 x.2 (e z)).mp hinc
    exact hh
  have hinj : Function.Injective (fun z : D.Between x y => (p z).2) := by
    intro z w hs
    have hp : p z = p w := Prod.ext ((hx z).trans (hx w).symm) hs
    have hp' := (D.route x.1).injective hp
    exact Subtype.ext ((he z).trans ((congrArg Sum.inl (congrArg Subtype.val hp')).trans (he w).symm))
  have hcard := Fintype.card_le_of_injective _ hinj
  rwa [D.card_between, Fintype.card_fin] at hcard

/-- Between two distinct vertices of one block, there is exactly one copy in each layer. -/
theorem multiplicity_within (v : V) {x y : ZMod (D.size v)} (hxy : x ≠ y) :
    D.graph.multiplicity (D.vertex v x) (D.vertex v y) = D.layers v := by
  classical
  let p := OddClique.orderedPair x y hxy
  let f : Fin (D.layers v) → D.Between (D.vertex v x) (D.vertex v y) :=
    fun i => ⟨Sum.inr ⟨v, (p, i)⟩,
      (OddClique.orderedPair_endpoints x y hxy).imp
        (fun h => ⟨congrArg (D.vertex v) h.1, congrArg (D.vertex v) h.2⟩)
        (fun h => ⟨congrArg (D.vertex v) h.1, congrArg (D.vertex v) h.2⟩)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hs : ((⟨v, (p,i)⟩ : D.Internal)) = ⟨v, (p,j)⟩ :=
      Sum.inr.inj (congrArg Subtype.val hij)
    exact congrArg Prod.snd ((Sigma.mk.inj hs).2.eq)
  have hsur : Function.Surjective f := by
    rintro ⟨e | ⟨w, e⟩, he⟩
    · exfalso
      apply B.loopless e
      rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
        exact (congrArg Sigma.fst ht).trans (congrArg Sigma.fst hh).symm
    · have hw : w = v := by
        rcases he with h | h <;> exact congrArg Sigma.fst h.1
      subst w
      have vone : Function.Injective (D.vertex v) := by
        intro a b hh
        exact (Sigma.mk.inj hh).2.eq
      have hp := OddClique.orderedPair_unique e.1 hxy
        (he.imp (fun h => ⟨vone h.1, vone h.2⟩)
          (fun h => ⟨vone h.1, vone h.2⟩))
      refine ⟨e.2, Subtype.ext ?_⟩
      have hprod : e = (p, e.2) := Prod.ext hp rfl
      exact congrArg (fun t => (Sum.inr (Sigma.mk v t) : D.Copy)) hprod.symm
  have heq := Fintype.card_of_bijective ⟨hinj, hsur⟩
  rw [Fintype.card_fin, D.card_between] at heq
  exact heq.symm

/-- A uniform cap follows from a layer bound within nonsingleton blocks and one of the
    three cross-block bounds for each distinct ordered pair of original vertices. -/
theorem maxMultiplicity_le {μ : ℕ}
    (hwithin : ∀ v, 1 < D.size v → D.layers v ≤ μ)
    (hacross : ∀ v w, v ≠ w →
      B.multiplicity v w ≤ μ ∨ D.layers v ≤ μ ∨ D.layers w ≤ μ) :
    D.graph.maxMultiplicity ≤ μ := by
  apply (D.graph.maxMultiplicity_le_iff μ).mpr
  intro x y
  by_cases hxy : x.1 = y.1
  · rcases x with ⟨v, x⟩
    rcases y with ⟨w, y⟩
    dsimp at hxy
    subst w
    by_cases h : x = y
    · subst y
      simp
    · have hn : 1 < D.size v := by
        have hf : Nontrivial (ZMod (D.size v)) := ⟨⟨x, y, h⟩⟩
        have hcard := Fintype.one_lt_card (α := ZMod (D.size v))
        rw [ZMod.card] at hcard
        exact hcard
      change D.graph.multiplicity (D.vertex v x) (D.vertex v y) ≤ μ
      rw [D.multiplicity_within v h]
      exact hwithin v hn
  · rcases hacross x.1 y.1 hxy with h | h | h
    · exact (D.multiplicity_across_le_base hxy).trans h
    · exact (D.multiplicity_across_le_layers hxy).trans h
    · rw [D.graph.multiplicity_comm]
      exact (D.multiplicity_across_le_layers (Ne.symm hxy)).trans h

end Stiebitz.OddExpansion

