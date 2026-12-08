import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Finite loopless multigraphs with distinct edge copies

The vertices and edge copies are separate finite types. Endpoint order is a
choice of presentation. Incidence, multiplicity, and proper colouring ignore it.
-/

namespace Stiebitz

/-- A loopless multigraph. Different elements of `E` may have the same endpoints. -/
structure Multigraph (V E : Type) where
  tail : E → V
  head : E → V
  loopless : ∀ e, tail e ≠ head e

namespace Multigraph

variable {V E : Type} (G : Multigraph V E)

/-- Incidence does not depend on the order in which the endpoints are supplied. -/
def Incides (v : V) (e : E) : Prop := G.tail e = v ∨ G.head e = v

instance [DecidableEq V] (v : V) (e : E) : Decidable (G.Incides v e) :=
  inferInstanceAs (Decidable (G.tail e = v ∨ G.head e = v))

/-- Adjacency of edge copies means that they have a common incident vertex. -/
def AdjacentEdges (e f : E) : Prop := ∃ v, G.Incides v e ∧ G.Incides v f

theorem adjacentEdges_comm {e f : E} : G.AdjacentEdges e f ↔ G.AdjacentEdges f e := by
  constructor <;> rintro ⟨v, he, hf⟩ <;> exact ⟨v, hf, he⟩

/-- The endpoint pair of an edge, considered without orientation. -/
def HasEndpoints (u v : V) (e : E) : Prop :=
  (G.tail e = u ∧ G.head e = v) ∨ (G.tail e = v ∧ G.head e = u)

instance [DecidableEq V] (u v : V) (e : E) : Decidable (G.HasEndpoints u v e) :=
  inferInstanceAs (Decidable ((G.tail e = u ∧ G.head e = v) ∨
    (G.tail e = v ∧ G.head e = u)))

theorem hasEndpoints_comm {u v : V} {e : E} : G.HasEndpoints u v e ↔ G.HasEndpoints v u e :=
  or_comm

theorem not_hasEndpoints_self (v : V) (e : E) : ¬ G.HasEndpoints v v e := by
  rintro (⟨ht, hh⟩ | ⟨ht, hh⟩) <;> exact G.loopless e (ht.trans hh.symm)

/-- A proper colouring with a given palette of `q` labels. -/
def ProperColoring {q : ℕ} (c : E → Fin q) : Prop :=
  ∀ ⦃e f⦄, e ≠ f → G.AdjacentEdges e f → c e ≠ c f

def EdgeColorable (q : ℕ) : Prop := ∃ c : E → Fin q, G.ProperColoring c

theorem edgeColorable_of_isEmpty [IsEmpty E] (q : ℕ) : G.EdgeColorable q :=
  ⟨isEmptyElim, fun {e} => isEmptyElim e⟩

theorem EdgeColorable.mono {q r : ℕ} (h : G.EdgeColorable q) (hqr : q ≤ r) :
    G.EdgeColorable r := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => Fin.castLE hqr (c e), ?_⟩
  intro e f hne hadj hcol
  exact hc hne hadj (Fin.ext (congrArg (fun x : Fin r => x.val) hcol))

/-- An edge-preserving embedding, with the chosen endpoint presentations respected. -/
structure Embedding {W F : Type} (H : Multigraph W F) where
  vertex : V ↪ W
  edge : E ↪ F
  tail_eq (e : E) : H.tail (edge e) = vertex (G.tail e)
  head_eq (e : E) : H.head (edge e) = vertex (G.head e)

variable {G} {W F : Type} {H : Multigraph W F}

theorem Embedding.incides (emb : G.Embedding H) {v : V} {e : E} :
    G.Incides v e → H.Incides (emb.vertex v) (emb.edge e) := by
  rintro (ht | hh)
  · exact Or.inl ((emb.tail_eq e).trans (congrArg emb.vertex ht))
  · exact Or.inr ((emb.head_eq e).trans (congrArg emb.vertex hh))

theorem Embedding.adjacentEdges (emb : G.Embedding H) {e f : E} :
    G.AdjacentEdges e f → H.AdjacentEdges (emb.edge e) (emb.edge f) := by
  rintro ⟨v, he, hf⟩
  exact ⟨emb.vertex v, emb.incides he, emb.incides hf⟩

/-- Restrict a colouring of a supergraph to the original edge copies. -/
theorem Embedding.properColoring (emb : G.Embedding H) {q : ℕ} {c : F → Fin q}
    (hc : H.ProperColoring c) : G.ProperColoring (c ∘ emb.edge) := by
  intro e f hne hadj
  exact hc (fun h => hne (emb.edge.injective h)) (emb.adjacentEdges hadj)

theorem Embedding.edgeColorable (emb : G.Embedding H) {q : ℕ} (h : H.EdgeColorable q) :
    G.EdgeColorable q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ∘ emb.edge, emb.properColoring hc⟩

variable (G)

def order [Fintype V] (_G : Multigraph V E) : ℕ := Fintype.card V

section FiniteEdges

variable [Fintype E] [DecidableEq V]

def incidentEdges (v : V) : Finset E := Finset.univ.filter (G.Incides v)

@[simp] theorem mem_incidentEdges {v : V} {e : E} : e ∈ G.incidentEdges v ↔ G.Incides v e := by
  simp [incidentEdges]

def degree (v : V) : ℕ := (G.incidentEdges v).card

def Regular (q : ℕ) : Prop := ∀ v, G.degree v = q

def insideEdges (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.tail e ∈ S ∧ G.head e ∈ S)

@[simp] theorem mem_insideEdges {S : Finset V} {e : E} :
    e ∈ G.insideEdges S ↔ G.tail e ∈ S ∧ G.head e ∈ S := by
  simp [insideEdges]

theorem insideEdges_mono : Monotone G.insideEdges := by
  intro S T h e he
  obtain ⟨ht, hh⟩ := (G.mem_insideEdges).mp he
  exact (G.mem_insideEdges).mpr ⟨h ht, h hh⟩

/-- Edge copies with one endpoint in each of the prescribed vertex sets. -/
def betweenEdges (S T : Finset V) : Finset E :=
  Finset.univ.filter (fun e =>
    (G.tail e ∈ S ∧ G.head e ∈ T) ∨ (G.tail e ∈ T ∧ G.head e ∈ S))

@[simp] theorem mem_betweenEdges {S T : Finset V} {e : E} :
    e ∈ G.betweenEdges S T ↔
      (G.tail e ∈ S ∧ G.head e ∈ T) ∨ (G.tail e ∈ T ∧ G.head e ∈ S) := by
  simp [betweenEdges]

theorem betweenEdges_comm (S T : Finset V) : G.betweenEdges S T = G.betweenEdges T S := by
  ext e
  simp [or_comm]

/-- Edge copies crossing the cut with shore `S`. -/
def cutEdges [Fintype V] (S : Finset V) : Finset E := G.betweenEdges S Sᶜ

@[simp] theorem mem_cutEdges [Fintype V] {S : Finset V} {e : E} :
    e ∈ G.cutEdges S ↔
      (G.tail e ∈ S ∧ G.head e ∉ S) ∨ (G.tail e ∉ S ∧ G.head e ∈ S) := by
  simp [cutEdges]

@[simp] theorem cutEdges_compl [Fintype V] (S : Finset V) : G.cutEdges Sᶜ = G.cutEdges S := by
  rw [cutEdges, compl_compl, G.betweenEdges_comm, cutEdges]

def edgesBetween (u v : V) : Finset E := Finset.univ.filter (G.HasEndpoints u v)

@[simp] theorem mem_edgesBetween {u v : V} {e : E} :
    e ∈ G.edgesBetween u v ↔ G.HasEndpoints u v e := by
  simp [edgesBetween]

def multiplicity (u v : V) : ℕ := (G.edgesBetween u v).card

theorem multiplicity_comm (u v : V) : G.multiplicity u v = G.multiplicity v u := by
  unfold multiplicity
  apply congrArg Finset.card
  ext e
  rw [G.mem_edgesBetween, G.mem_edgesBetween, G.hasEndpoints_comm]

@[simp] theorem multiplicity_self (v : V) : G.multiplicity v v = 0 := by
  rw [multiplicity, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact G.not_hasEndpoints_self v e (G.mem_edgesBetween.mp he)

theorem multiplicity_le_degree (u v : V) : G.multiplicity u v ≤ G.degree u := by
  apply Finset.card_le_card
  intro e he
  apply G.mem_incidentEdges.mpr
  rcases G.mem_edgesBetween.mp he with ⟨ht, _⟩ | ⟨_, hh⟩
  · exact Or.inl ht
  · exact Or.inr hh

/-- The odd-set capacity inequalities with `q` colours. -/
def OddCapacity (q : ℕ) : Prop :=
  ∀ S : Finset V, Odd S.card → 2 * (G.insideEdges S).card ≤ q * (S.card - 1)

theorem OddCapacity.mono {q r : ℕ} (h : G.OddCapacity q) (hqr : q ≤ r) : G.OddCapacity r :=
  fun S hS => (h S hS).trans (Nat.mul_le_mul_right _ hqr)

end FiniteEdges

section FiniteGraph

variable [Fintype V] [Fintype E] [DecidableEq V]

def maxDegree : ℕ := Finset.univ.sup G.degree

def maxMultiplicity : ℕ := Finset.univ.sup (fun p : V × V => G.multiplicity p.1 p.2)

theorem degree_le_maxDegree (v : V) : G.degree v ≤ G.maxDegree :=
  Finset.le_sup (Finset.mem_univ v)

theorem maxDegree_le_iff (q : ℕ) : G.maxDegree ≤ q ↔ ∀ v, G.degree v ≤ q := by
  simp [maxDegree, Finset.sup_le_iff]

theorem exists_degree_eq_maxDegree [Nonempty V] : ∃ v, G.degree v = G.maxDegree := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty G.degree
  exact ⟨v, hv.symm⟩

theorem multiplicity_le_maxMultiplicity (u v : V) : G.multiplicity u v ≤ G.maxMultiplicity := by
  exact Finset.le_sup (s := Finset.univ) (f := fun p : V × V => G.multiplicity p.1 p.2)
    (Finset.mem_univ (u, v))

theorem maxMultiplicity_le_iff (μ : ℕ) : G.maxMultiplicity ≤ μ ↔ ∀ u v, G.multiplicity u v ≤ μ := by
  simp [maxMultiplicity, Finset.sup_le_iff]

theorem exists_multiplicity_eq_maxMultiplicity [Nonempty V] :
    ∃ u v, G.multiplicity u v = G.maxMultiplicity := by
  obtain ⟨⟨u, v⟩, _, huv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : V × V => G.multiplicity p.1 p.2)
  exact ⟨u, v, huv.symm⟩

theorem maxMultiplicity_le_maxDegree : G.maxMultiplicity ≤ G.maxDegree :=
  (G.maxMultiplicity_le_iff _).mpr fun u v =>
    (G.multiplicity_le_degree u v).trans (G.degree_le_maxDegree u)

theorem maxMultiplicity_pos_of_edge (e : E) : 0 < G.maxMultiplicity := by
  have he : e ∈ G.edgesBetween (G.tail e) (G.head e) := G.mem_edgesBetween.mpr (Or.inl ⟨rfl, rfl⟩)
  exact (Finset.card_pos.mpr ⟨e, he⟩).trans_le (G.multiplicity_le_maxMultiplicity _ _)

theorem isEmpty_of_maxMultiplicity_eq_zero (h : G.maxMultiplicity = 0) : IsEmpty E :=
  ⟨fun e => Nat.ne_of_gt (G.maxMultiplicity_pos_of_edge e) h⟩

end FiniteGraph

end Multigraph

end Stiebitz
