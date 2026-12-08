import StiebitzOverfull.RegularizationForestFlow
import StiebitzOverfull.RegularizationGroups
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} (G : Multigraph V E)

private def forestSupport : SimpleGraph V where
  Adj u v := ∃ e, G.HasEndpoints u v e
  symm := by constructor; intro _ _ h; obtain ⟨e, he⟩ := h; exact ⟨e, G.hasEndpoints_comm.mp he⟩
  loopless := by constructor; intro v h; obtain ⟨e, he⟩ := h; exact G.not_hasEndpoints_self v e he

private theorem SimpleGraph.exists_adj_closer {H : SimpleGraph V} {u v : V}
    (h : H.Reachable u v) (hne : u ≠ v) : ∃ w, H.Adj u w ∧ H.dist w v < H.dist u v := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact (hne rfl).elim
  | cons hadj rest =>
    exact ⟨_, hadj, (H.dist_le rest).trans_lt (by rw [← hp]; simp)⟩

/-- A rooted spanning forest, keeping an actual copy of the edge used
for each parent link. Components are labelled by their chosen root.
The auxiliary vertex `none` is the common parent of all component roots. -/
structure ParentForest where
  componentRoot : V → V
  link : V → Option (V × E)
  rank : Option V → ℕ
  root_fixed (v : V) : componentRoot (componentRoot v) = componentRoot v
  same_component (e : E) : componentRoot (G.tail e) = componentRoot (G.head e)
  link_none_iff (v : V) : link v = none ↔ v = componentRoot v
  link_endpoints {v w : V} {e : E} : link v = some (w, e) → G.HasEndpoints v w e
  rank_decreases (v : V) : rank ((link v).map Prod.fst) < rank (some v)

theorem exists_parentForest : Nonempty G.ParentForest := by
  classical
  let H := G.forestSupport
  let C := H.connectedComponentMk
  let ρ (c : H.ConnectedComponent) : V := c.out
  have hρ (c : H.ConnectedComponent) : C (ρ c) = c := Quot.out_eq c
  let r (v : V) := ρ (C v)
  have hc (v : V) : C (r v) = C v := hρ _
  let d (v : V) := H.dist v (r v)
  have hn (v : V) (h : v ≠ r v) :
      ∃ p : V × E, G.HasEndpoints v p.1 p.2 ∧ H.dist p.1 (r v) < H.dist v (r v) := by
    obtain ⟨w, ha, hdist⟩ :=
      SimpleGraph.exists_adj_closer (SimpleGraph.ConnectedComponent.exact (hc v).symm) h
    obtain ⟨e, he⟩ := ha
    exact ⟨(w, e), he, hdist⟩
  let L (v : V) : Option (V × E) := if h : v ≠ r v then some ((hn v h).choose) else none
  refine ⟨⟨r, L, (fun o => o.elim 0 (fun v => d v + 1)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    exact congrArg ρ (hc v)
  · intro e
    apply congrArg ρ
    have ha : H.Adj (G.tail e) (G.head e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
    exact SimpleGraph.ConnectedComponent.sound ha.reachable
  · intro v
    by_cases h : v ≠ r v
    · unfold L
      rw [dif_pos h]
      exact iff_of_false (by simp) h
    · unfold L
      rw [dif_neg h]
      exact iff_of_true rfl (not_not.mp h)
  · intro v w e hL
    by_cases h : v ≠ r v
    · have hEq : (hn v h).choose = (w, e) := by
        simpa only [L, dif_pos h, Option.some.injEq] using hL
      exact Eq.mp (congrArg (fun p : V × E => G.HasEndpoints v p.1 p.2) hEq) (hn v h).choose_spec.1
    · simp only [L, dif_neg h] at hL
      cases hL
  · intro v
    by_cases h : v ≠ r v
    · have hw : r (hn v h).choose.1 = r v := by
        apply congrArg ρ
        have ha : H.Adj v (hn v h).choose.1 := ⟨_, (hn v h).choose_spec.1⟩
        exact (SimpleGraph.ConnectedComponent.sound ha.reachable).symm
      simp only [L, dif_pos h, Option.map_some, Option.elim_some, d, hw]
      exact Nat.add_lt_add_right (hn v h).choose_spec.2 1
    · simp only [L, dif_neg h, Option.map_none, Option.elim_none, Option.elim_some]
      omega

end Stiebitz.Multigraph
