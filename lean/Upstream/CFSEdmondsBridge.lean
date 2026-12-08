import Upstream.CFSMultigraphBridge
import StiebitzOverfull.EdmondsApproximation

/-! Endpoint-model translation for the perfect-matching polytope input used by
    Chen–Folz–Shan.  The statements here import only the upstream graph model. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E : Type}

/-- Keep every labeled edge copy and use its upstream ordered endpoints. -/
def fromCFS (H : Overfull.V64.Multigraph V E) : Multigraph V E where
  tail e := (H.ends e).1
  head e := (H.ends e).2
  loopless := H.loopless

@[simp] theorem incides_fromCFS (H : Overfull.V64.Multigraph V E) (v : V) (e : E) :
    (fromCFS H).Incides v e ↔ H.Incident v e := by
  unfold Incides Overfull.V64.Multigraph.Incident fromCFS
  exact or_congr eq_comm eq_comm

theorem incidentEdges_fromCFS [Fintype E] [DecidableEq V]
    (H : Overfull.V64.Multigraph V E) (v : V) :
    (fromCFS H).incidentEdges v = H.incidentEdges v := by
  ext e
  simp only [mem_incidentEdges, Overfull.V64.Multigraph.mem_incidentEdges, incides_fromCFS]

/-- The upstream cut endpoints, written without importing the full upstream cut development. -/
noncomputable def cfsBoundaryCopies [Fintype E] (H : Overfull.V64.Multigraph V E)
    (S : Finset V) : Finset E :=
  univ.filter (fun e => ((H.ends e).1 ∈ S ∨ (H.ends e).2 ∈ S) ∧
    ¬ ((H.ends e).1 ∈ S ∧ (H.ends e).2 ∈ S))

theorem cutEdges_fromCFS [Fintype E] [Fintype V] [DecidableEq V]
    (H : Overfull.V64.Multigraph V E) (S : Finset V) :
    (fromCFS H).cutEdges S = cfsBoundaryCopies H S := by
  ext e
  simp only [mem_cutEdges, cfsBoundaryCopies, fromCFS, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- The two upstream perfect-matching conditions on actual edge copies. -/
def CFSPerfectMatching (H : Overfull.V64.Multigraph V E) (M : Finset E) : Prop :=
  (∀ ⦃v e f⦄, e ∈ M → f ∈ M → H.Incident v e → H.Incident v f → e = f) ∧
    ∀ v, ∃ e ∈ M, H.Incident v e

theorem cfsPerfectMatching_fromCFS [Fintype E] [DecidableEq E] [DecidableEq V]
    (H : Overfull.V64.Multigraph V E) {M : Finset E}
    (h : (fromCFS H).PerfectMatching M) : CFSPerfectMatching H M := by
  constructor
  · intro v e f he hf hve hvf
    have he' : e ∈ M ∩ (fromCFS H).incidentEdges v :=
      Finset.mem_inter.mpr ⟨he, (fromCFS H).mem_incidentEdges.mpr ((incides_fromCFS H v e).mpr hve)⟩
    have hf' : f ∈ M ∩ (fromCFS H).incidentEdges v :=
      Finset.mem_inter.mpr ⟨hf, (fromCFS H).mem_incidentEdges.mpr ((incides_fromCFS H v f).mpr hvf)⟩
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (h v)
    rw [hz,Finset.mem_singleton] at he' hf'
    exact he'.trans hf'.symm
  · intro v
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (h v)
    have hmem : z ∈ M ∩ (fromCFS H).incidentEdges v := by rw [hz]; simp
    obtain ⟨hM,hv⟩ := Finset.mem_inter.mp hmem
    exact ⟨z,hM,(incides_fromCFS H _ _).mp ((fromCFS H).mem_incidentEdges.mp hv)⟩

end Stiebitz.Multigraph

namespace Stiebitz

/-- The upstream Edmonds input, with the cut and perfect-matching predicates expanded. -/
def CFSMatchingPolytope : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (H : Overfull.V64.Multigraph V E) (x : E → ℝ),
    (∀ e, 0 ≤ x e) → (∀ v, ∑ e ∈ H.incidentEdges v, x e = 1) →
    (∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ Multigraph.cfsBoundaryCopies H S, x e) →
    ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset E) (p : ι → ℝ),
      (∀ i, Multigraph.CFSPerfectMatching H (M i)) ∧
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ e, (∑ i, if e ∈ M i then p i else 0) = x e

/-- Goldberg–Seymour supplies all the empirical classes; compactness supplies the exact law. -/
theorem cfsMatchingPolytope_of_goldbergSeymour
    (hgold : GoldbergSeymourBound) : CFSMatchingPolytope := by
  classical
  intro V E _ _ H x hx hv hc
  let G := Multigraph.fromCFS H
  have hv' : ∀ v, ∑ e ∈ G.incidentEdges v, x e = 1 := by
    intro v
    rw [Multigraph.incidentEdges_fromCFS]
    exact hv v
  have hc' : ∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.cutEdges S, x e := by
    intro S hS
    rw [Multigraph.cutEdges_fromCFS]
    exact hc S hS
  obtain ⟨p,hp0,hp1,hpx⟩ := G.matchingLaw_of_goldbergSeymour hgold x hx hv' hc'
  exact ⟨G.PerfectMatchings, inferInstance, Subtype.val, p,
    fun M => Multigraph.cfsPerfectMatching_fromCFS H M.property, hp0, hp1, hpx⟩

end Stiebitz

