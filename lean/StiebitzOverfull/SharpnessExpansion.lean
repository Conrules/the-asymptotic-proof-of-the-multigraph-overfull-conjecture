import StiebitzOverfull.SharpnessCover
import StiebitzOverfull.SharpnessOddClique

/-! Replacing vertices by odd complete blocks preserves a twofold matching cover. -/

open Finset
open scoped BigOperators
open scoped Classical

namespace Stiebitz

variable {V E I : Type}

structure OddExpansion (B : Multigraph V E) where
  size : V → ℕ
  odd : ∀ v, Odd (size v)
  layers : V → ℕ
  route : ∀ v, {e : E // B.Incides v e} ≃ OddClique.Slot (size v) (layers v)

namespace OddExpansion

variable {B : Multigraph V E} (D : OddExpansion B)

instance sizeNeZero (v : V) : NeZero (D.size v) := by
  obtain ⟨k, hk⟩ := D.odd v
  exact ⟨by omega⟩

abbrev Vertex := Σ v : V, ZMod (D.size v)
abbrev Internal := Σ v : V, OddClique.Copy (D.size v) (D.layers v)
abbrev Copy := E ⊕ D.Internal

/-- The first coordinate remembers the original vertex of a block. -/
def vertex (v : V) (x : ZMod (D.size v)) : D.Vertex := ⟨v, x⟩

def tail : D.Copy → D.Vertex
  | .inl e => D.vertex (B.tail e) ((D.route (B.tail e) ⟨e, Or.inl rfl⟩).1)
  | .inr ⟨v, e⟩ => D.vertex v e.1.val.1

def head : D.Copy → D.Vertex
  | .inl e => D.vertex (B.head e) ((D.route (B.head e) ⟨e, Or.inr rfl⟩).1)
  | .inr ⟨v, e⟩ => D.vertex v e.1.val.2

def graph : Multigraph D.Vertex D.Copy where
  tail := D.tail
  head := D.head
  loopless e := by
    intro he
    rcases e with e | ⟨v, e⟩
    · exact B.loopless e (congrArg Sigma.fst he)
    · exact (OddClique.graph _ _).loopless e (Sigma.mk.inj he).2.eq

theorem incides_external (v : V) (x : ZMod (D.size v)) (e : E) :
    D.graph.Incides (D.vertex v x) (Sum.inl e) ↔
      ∃ h : B.Incides v e, (D.route v ⟨e, h⟩).1 = x := by
  constructor
  · rintro (ht | hh)
    · have he : B.tail e = v := congrArg Sigma.fst ht
      subst v
      exact ⟨Or.inl rfl, (Sigma.mk.inj ht).2.eq⟩
    · have he : B.head e = v := congrArg Sigma.fst hh
      subst v
      exact ⟨Or.inr rfl, (Sigma.mk.inj hh).2.eq⟩
  · rintro ⟨h, hm⟩
    rcases h with ht | hh
    · subst v
      exact Or.inl (congrArg (D.vertex _) hm)
    · subst v
      exact Or.inr (congrArg (D.vertex _) hm)

theorem incides_internal (v : V) (x : ZMod (D.size v))
    (e : OddClique.Copy (D.size v) (D.layers v)) :
    D.graph.Incides (D.vertex v x) (Sum.inr ⟨v, e⟩) ↔
      (OddClique.graph (D.size v) (D.layers v)).Incides x e := by
  constructor
  · rintro (h | h)
    · exact Or.inl (Sigma.mk.inj h).2.eq
    · exact Or.inr (Sigma.mk.inj h).2.eq
  · rintro (h | h)
    · exact Or.inl (congrArg (D.vertex _) h)
    · exact Or.inr (congrArg (D.vertex _) h)

theorem incides_internal_index {v w : V} {x : ZMod (D.size v)}
    {e : OddClique.Copy (D.size w) (D.layers w)}
    (h : D.graph.Incides (D.vertex v x) (Sum.inr ⟨w, e⟩)) : w = v := by
  rcases h with ht | hh
  · exact congrArg Sigma.fst ht
  · exact congrArg Sigma.fst hh

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I] {q : ℕ}
  (C : B.TwofoldCover (I := I) q)

private noncomputable def chosen (i : I) (v : V) : {e : E // B.Incides v e} :=
  ⟨Classical.choose (C.perfect i v), (Classical.choose_spec (C.perfect i v)).1.2⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem chosen_mem (i : I) (v : V) : (chosen C i v).val ∈ C.matching i :=
  (Classical.choose_spec (C.perfect i v)).1.1

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem eq_chosen {i : I} {v : V} (e : {e : E // B.Incides v e})
    (he : e.val ∈ C.matching i) : e = chosen C i v :=
  Subtype.ext ((Classical.choose_spec (C.perfect i v)).2 e.val ⟨he, e.property⟩)

private noncomputable def lifted (i : I) : Finset D.Copy := by
  classical
  exact univ.filter (fun f => match f with
    | .inl e => e ∈ C.matching i
    | .inr ⟨v, e⟩ => OddClique.slot e = D.route v (chosen C i v))

omit [DecidableEq V] in
private theorem mem_lifted_external (i : I) (e : E) :
    Sum.inl e ∈ D.lifted C i ↔ e ∈ C.matching i := by simp [lifted]

omit [DecidableEq V] in
private theorem mem_lifted_internal (i : I) (v : V)
    (e : OddClique.Copy (D.size v) (D.layers v)) :
    Sum.inr ⟨v, e⟩ ∈ D.lifted C i ↔ OddClique.slot e = D.route v (chosen C i v) := by
  simp [lifted]

omit [DecidableEq V] in
private theorem lifted_perfect (i : I) (a : D.Vertex) :
    ∃! f, f ∈ D.lifted C i ∧ D.graph.Incides a f := by
  rcases a with ⟨v, x⟩
  let e := chosen C i v
  let z := D.route v e
  have external (f : E) (hf : Sum.inl f ∈ D.lifted C i)
      (ha : D.graph.Incides (D.vertex v x) (Sum.inl f)) : f = e.val ∧ z.1 = x := by
    obtain ⟨hc, ha⟩ := (D.incides_external v x f).mp ha
    have hh := eq_chosen C (⟨f, hc⟩ : {e : E // B.Incides v e})
      ((D.mem_lifted_external C i f).mp hf)
    rw [hh] at ha
    exact ⟨congrArg Subtype.val hh, ha⟩
  by_cases hx : z.1 = x
  · refine ⟨Sum.inl e.val, ⟨(D.mem_lifted_external C i e.val).mpr (chosen_mem C i v),
      (D.incides_external v x e.val).mpr ⟨e.property, hx⟩⟩, ?_⟩
    rintro (f | ⟨w, f⟩) ⟨hf, hi⟩
    · exact congrArg Sum.inl (external f hf hi).1
    · have hw := D.incides_internal_index hi
      subst w
      have hs := (D.mem_lifted_internal C i v f).mp hf
      have hi' := (D.incides_internal v x f).mp hi
      change OddClique.slot f = z at hs
      have hn := OddClique.not_incides_omitted (D.odd v)
        (show OddClique.slot f = (z.1, z.2) from hs)
      exact False.elim (hn (hx ▸ hi'))
  · obtain ⟨f, ⟨hf, hs⟩, hu⟩ :=
      OddClique.existsUnique_incides_slot (D.odd v) x z.1 z.2 (Ne.symm hx)
    refine ⟨Sum.inr ⟨v, f⟩, ⟨(D.mem_lifted_internal C i v f).mpr hs,
      (D.incides_internal v x f).mpr hf⟩, ?_⟩
    rintro (f' | ⟨w, f'⟩) ⟨hm, hi⟩
    · exact False.elim (hx (external f' hm hi).2)
    · have hw := D.incides_internal_index hi
      subst w
      have h := hu f' ⟨(D.incides_internal v x f').mp hi,
        (D.mem_lifted_internal C i v f').mp hm⟩
      exact congrArg (fun g => (Sum.inr (Sigma.mk v g) : D.Copy)) h

omit [DecidableEq V] in
private theorem lifted_twice [DecidableEq D.Copy] (f : D.Copy) :
    (univ.filter (fun i => f ∈ D.lifted C i)).card = 2 := by
  classical
  rcases f with e | ⟨v, e⟩
  · have he : univ.filter (fun i => Sum.inl e ∈ D.lifted C i) =
        univ.filter (fun i => e ∈ C.matching i) := by
      ext i
      simp [D.mem_lifted_external C]
    rw [he, C.twice]
  · let a := (D.route v).symm (OddClique.slot e)
    have he : univ.filter (fun i => Sum.inr ⟨v, e⟩ ∈ D.lifted C i) =
        univ.filter (fun i => a.val ∈ C.matching i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.mem_lifted_internal C]
      constructor
      · intro hi
        have hh : a = chosen C i v := by
          rw [← (D.route v).symm_apply_apply (chosen C i v), ← hi]
        rw [hh]
        exact chosen_mem C i v
      · intro hi
        rw [← eq_chosen C a hi]
        exact ((D.route v).apply_symm_apply _).symm
    rw [he, C.twice]

/-- Lift each base matching by filling the selected slot in every odd block. -/
noncomputable def liftCover : Multigraph.TwofoldCover (I := I) D.graph q where
  matching := D.lifted C
  size := C.size
  perfect := D.lifted_perfect C
  twice := D.lifted_twice C

include C in
theorem oddCapacity : D.graph.OddCapacity q := (D.liftCover C).oddCapacity

end OddExpansion

end Stiebitz

