import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Stiebitz

open Finset

/-- The balanced bipartite graph version of the `> L/2` minimum-degree
criterion used for restoring boundary slots. -/
theorem exists_dense_matching {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (r : A → B → Prop) [DecidableRel r] (hcard : Fintype.card A = Fintype.card B)
    (hl : ∀ a, Fintype.card B < 2 * (univ.filter (r a)).card)
    (hr : ∀ b, Fintype.card A < 2 * (univ.filter (fun a => r a b)).card) :
    ∃ f : A ≃ B, ∀ a, r a (f a) := by
  classical
  have hh : ∀ S : Finset A, S.card ≤ (univ.filter (fun b => ∃ a ∈ S, r a b)).card := by
    intro S
    let N := univ.filter (fun b => ∃ a ∈ S, r a b)
    change S.card ≤ N.card
    by_cases hs : 2 * S.card ≤ Fintype.card A
    · by_cases h : S.Nonempty
      · obtain ⟨a, ha⟩ := h
        have hsub : univ.filter (r a) ⊆ N := by
          intro b hb
          exact mem_filter.mpr ⟨mem_univ _, ⟨a, ha, (mem_filter.mp hb).2⟩⟩
        have hle := card_le_card hsub
        have hlt := hl a
        omega
      · simp [not_nonempty_iff_eq_empty.mp h]
    · have hN : N = univ := by
        ext b
        simp only [mem_univ, iff_true]
        by_contra hb
        have hsub : univ.filter (fun a => r a b) ⊆ Sᶜ := by
          intro a ha
          apply mem_compl.mpr
          intro haS
          exact hb (mem_filter.mpr ⟨mem_univ _, ⟨a, haS, (mem_filter.mp ha).2⟩⟩)
        have hle := card_le_card hsub
        have hlt := hr b
        rw [card_compl] at hle
        omega
      rw [hN, card_univ, ← hcard]
      exact card_le_univ _
  obtain ⟨f, hfinj, hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hh
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩)
  exact ⟨e, hf⟩

/-- A bound on forbidden options in each direction gives a bijective
assignment if it is strictly less than half the side size. -/
theorem exists_matching_of_forbidden_bound {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (forbidden : A → B → Prop) [DecidableRel forbidden]
    (hcard : Fintype.card A = Fintype.card B) (d : ℕ) (h : 2 * d < Fintype.card A)
    (hl : ∀ a, (univ.filter (forbidden a)).card ≤ d)
    (hr : ∀ b, (univ.filter (fun a => forbidden a b)).card ≤ d) :
    ∃ f : A ≃ B, ∀ a, ¬ forbidden a (f a) := by
  classical
  apply exists_dense_matching (fun a b => ¬ forbidden a b) hcard
  · intro a
    have hs := card_filter_add_card_filter_not (s := (univ : Finset B)) (p := forbidden a)
    rw [card_univ] at hs
    have ha := hl a
    omega
  · intro b
    have hs := card_filter_add_card_filter_not (s := (univ : Finset A)) (p := fun a => forbidden a b)
    rw [card_univ] at hs
    have hb := hr b
    omega

/-- A family meeting a given endpoint set in at least one vertex has at
most `|S| d` members if each vertex is in at most `d` of its endpoint sets. -/
theorem conflict_count_le {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    (ends : I → Finset V) (S : Finset V) (d : ℕ)
    (h : ∀ v ∈ S, (univ.filter (fun i => v ∈ ends i)).card ≤ d) :
    (univ.filter (fun i => ¬ Disjoint S (ends i))).card ≤ S.card * d := by
  classical
  have heq : univ.filter (fun i => ¬ Disjoint S (ends i)) =
      S.biUnion (fun v => univ.filter (fun i => v ∈ ends i)) := by
    ext i
    simp [disjoint_left]
  rw [heq]
  exact card_biUnion_le_card_mul S _ d h

/-- Pair two equally large collections of circuits so that each pair has
disjoint real endpoints. In the boundary argument `b = 8`, so the density
condition is `16 d < t`. -/
theorem exists_disjoint_endpoint_pairing {A B V : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq V] (left : A → Finset V) (right : B → Finset V)
    (hcard : Fintype.card A = Fintype.card B) (b d : ℕ) (hlarge : 2 * (b * d) < Fintype.card A)
    (hL : ∀ a, (left a).card ≤ b) (hR : ∀ x, (right x).card ≤ b)
    (hdL : ∀ v, (univ.filter (fun a => v ∈ left a)).card ≤ d)
    (hdR : ∀ v, (univ.filter (fun x => v ∈ right x)).card ≤ d) :
    ∃ f : A ≃ B, ∀ a, Disjoint (left a) (right (f a)) := by
  classical
  have hleft (a : A) : (univ.filter (fun x => ¬ Disjoint (left a) (right x))).card ≤ b * d :=
    (conflict_count_le right (left a) d (fun v _ => hdR v)).trans (Nat.mul_le_mul_right d (hL a))
  have hright (x : B) : (univ.filter (fun a => ¬ Disjoint (left a) (right x))).card ≤ b * d := by
    simp_rw [disjoint_comm (a := left _)]
    exact (conflict_count_le left (right x) d (fun v _ => hdL v)).trans (Nat.mul_le_mul_right d (hR x))
  obtain ⟨f, hf⟩ := exists_matching_of_forbidden_bound
    (fun a x => ¬ Disjoint (left a) (right x)) hcard (b * d) hlarge hleft hright
  exact ⟨f, fun a => not_not.mp (hf a)⟩

end Stiebitz
