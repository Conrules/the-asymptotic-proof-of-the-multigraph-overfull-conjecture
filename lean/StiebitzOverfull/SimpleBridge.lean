import StiebitzOverfull.Palette
import StiebitzOverfull.RegularizationCounting
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-! A simple layer of edge copies and its Mathlib `SimpleGraph` support. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Multigraph V E)

/-- The simple graph of endpoint pairs with positive multiplicity. -/
def simpleSupport : SimpleGraph V where
  Adj u v := 0 < G.multiplicity u v
  symm.symm u v h := by rwa [G.multiplicity_comm v u]
  loopless.irrefl u := by simp

instance : DecidableRel G.simpleSupport.Adj :=
  fun u v => inferInstanceAs (Decidable (0 < G.multiplicity u v))

/-- The unordered endpoint pair belonging to an edge copy, in the simple support. -/
def supportEdge (e : E) : G.simpleSupport.edgeSet := by
  refine ⟨s(G.tail e, G.head e), (SimpleGraph.mem_edgeSet G.simpleSupport).mpr ?_⟩
  exact Finset.card_pos.mpr ⟨e, G.mem_edgesBetween.mpr (Or.inl ⟨rfl, rfl⟩)⟩

theorem mem_supportEdge_iff {e : E} {v : V} :
    v ∈ (G.supportEdge e : Sym2 V) ↔ G.Incides v e := by
  change v ∈ s(G.tail e, G.head e) ↔ _
  rw [Sym2.mem_iff, Incides]
  exact or_congr eq_comm eq_comm

theorem supportEdge_surjective : Function.Surjective G.supportEdge := by
  intro w
  obtain ⟨z, hz⟩ := w
  induction z using Sym2.inductionOn with
  | _ u v =>
    have hm : 0 < G.multiplicity u v := (SimpleGraph.mem_edgeSet G.simpleSupport).mp hz
    obtain ⟨e, he⟩ := Finset.card_pos.mp hm
    refine ⟨e, Subtype.ext ?_⟩
    change s(G.tail e, G.head e) = s(u, v)
    exact Sym2.eq_iff.mpr (G.mem_edgesBetween.mp he)

variable [Fintype V]

theorem supportEdge_injective (hcap : G.maxMultiplicity ≤ 1) : Function.Injective G.supportEdge := by
  intro e f hef
  have hpair : s(G.tail f, G.head f) = s(G.tail e, G.head e) :=
    congrArg (fun z : G.simpleSupport.edgeSet => (z : Sym2 V)) hef.symm
  have hcard : (G.edgesBetween (G.tail e) (G.head e)).card ≤ 1 :=
    (G.multiplicity_le_maxMultiplicity _ _).trans hcap
  exact Finset.card_le_one.mp hcard e (G.mem_edgesBetween.mpr (Or.inl ⟨rfl, rfl⟩)) f
    (G.mem_edgesBetween.mpr (Sym2.eq_iff.mp hpair))

/-- A multiplicity-one layer has precisely the edges of its simple support. -/
noncomputable def supportEdgeEquiv (hcap : G.maxMultiplicity ≤ 1) : E ≃ G.simpleSupport.edgeSet :=
  Equiv.ofBijective G.supportEdge ⟨G.supportEdge_injective hcap, G.supportEdge_surjective⟩

theorem support_degree_eq (hcap : G.maxMultiplicity ≤ 1) (v : V) :
    G.simpleSupport.degree v = G.degree v := by
  rw [G.degree_eq_sum_multiplicity, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  apply Finset.sum_congr rfl
  intro u _
  have h := (G.multiplicity_le_maxMultiplicity v u).trans hcap
  change (if 0 < G.multiplicity v u then 1 else 0) = G.multiplicity v u
  split <;> omega

section Colouring

variable {q : ℕ}

/-- Pull back a proper simple line-graph colouring to the labelled edge copies. -/
def fromLineColouring (hcap : G.maxMultiplicity ≤ 1)
    (C : G.simpleSupport.lineGraph.Coloring (Fin q)) : G.ColouringOn univ q where
  colour e := C (G.supportEdge e)
  proper := by
    intro e f hne hadj
    obtain ⟨v, he, hf⟩ := hadj
    apply C.valid
    exact SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun h => hne (Subtype.ext (G.supportEdge_injective hcap h)),
        v, G.mem_supportEdge_iff.mpr he, G.mem_supportEdge_iff.mpr hf⟩

/-- The palette of the simple line-graph colouring is preserved at every vertex. -/
theorem fromLineColouring_palette_iff (hcap : G.maxMultiplicity ≤ 1)
    (C : G.simpleSupport.lineGraph.Coloring (Fin q)) (v : V) (i : Fin q) :
    i ∈ (G.fromLineColouring hcap C).coloursAt v ↔
      ∃ e : G.simpleSupport.edgeSet, v ∈ (e : Sym2 V) ∧ C e = i := by
  rw [ColouringOn.mem_coloursAt]
  constructor
  · rintro ⟨e, hinc, hcolour⟩
    exact ⟨G.supportEdge e, G.mem_supportEdge_iff.mpr hinc, hcolour⟩
  · rintro ⟨e, hinc, hcolour⟩
    obtain ⟨f, rfl⟩ := G.supportEdge_surjective e
    exact ⟨⟨f, Finset.mem_univ _⟩, G.mem_supportEdge_iff.mp hinc, hcolour⟩

end Colouring

end Stiebitz.Multigraph
