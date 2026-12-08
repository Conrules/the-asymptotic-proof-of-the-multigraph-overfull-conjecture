import StiebitzOverfull.Basic
import Mathlib.Data.Nat.Find

/-!
# The first uncolourable spanning subgraph

Restrict a proper `(q + 1)`-colouring to all but its last colour. A minimal
uncolourable enlargement is uncolourable for the first time, and its deleted
edges lie in a single matching.
-/

namespace Stiebitz.Multigraph

variable {V E : Type} (G : Multigraph V E)

/-- The spanning multigraph retaining exactly the specified edge copies. -/
def onEdges (s : Finset E) : Multigraph V ↥s where
  tail e := G.tail e
  head e := G.head e
  loopless e := G.loopless e

@[simp] theorem onEdges_tail (s : Finset E) (e : ↥s) : (G.onEdges s).tail e = G.tail e := rfl
@[simp] theorem onEdges_head (s : Finset E) (e : ↥s) : (G.onEdges s).head e = G.head e := rfl

@[simp] theorem onEdges_incides (s : Finset E) (v : V) (e : ↥s) :
    (G.onEdges s).Incides v e ↔ G.Incides v e := Iff.rfl

@[simp] theorem onEdges_adjacentEdges (s : Finset E) (e f : ↥s) :
    (G.onEdges s).AdjacentEdges e f ↔ G.AdjacentEdges (e : E) (f : E) := Iff.rfl

def onEdgesEmbedding (s : Finset E) : (G.onEdges s).Embedding G where
  vertex := Function.Embedding.refl V
  edge := Function.Embedding.subtype (fun e => e ∈ s)
  tail_eq _ := rfl
  head_eq _ := rfl

def onEdgesEmbeddingOfSubset {s t : Finset E} (hst : s ⊆ t) :
    (G.onEdges s).Embedding (G.onEdges t) where
  vertex := Function.Embedding.refl V
  edge := ⟨fun e => ⟨e, hst e.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : ↥t => x.val) h)⟩
  tail_eq _ := rfl
  head_eq _ := rfl

theorem onEdges_colorable_of_subset {s t : Finset E} {q : ℕ} (hst : s ⊆ t)
    (h : (G.onEdges t).EdgeColorable q) : (G.onEdges s).EdgeColorable q :=
  (G.onEdgesEmbeddingOfSubset hst).edgeColorable h

section FiniteEdges

variable [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem onEdges_univ_colorable_iff (q : ℕ) :
    (G.onEdges Finset.univ).EdgeColorable q ↔ G.EdgeColorable q := by
  let emb : G.Embedding (G.onEdges Finset.univ) := {
    vertex := Function.Embedding.refl V
    edge := ⟨fun e => ⟨e, Finset.mem_univ _⟩, fun _ _ h => congrArg Subtype.val h⟩
    tail_eq := fun _ => rfl
    head_eq := fun _ => rfl
  }
  exact ⟨emb.edgeColorable, (G.onEdgesEmbedding _).edgeColorable⟩

private theorem map_filter_subtype (s : Finset E) (p : E → Prop) [DecidablePred p] :
    ((Finset.univ : Finset ↥s).filter (fun (e : ↥s) => p e.val)).map
      (Function.Embedding.subtype (fun e => e ∈ s)) = ((Finset.univ : Finset E).filter p) ∩ s := by
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf, f.property⟩
  · rintro ⟨he, hs⟩
    exact ⟨⟨e, hs⟩, he, rfl⟩

variable [DecidableEq V]

theorem onEdges_degree (s : Finset E) (v : V) :
    (G.onEdges s).degree v = (G.incidentEdges v ∩ s).card := by
  unfold degree incidentEdges
  rw [← map_filter_subtype s (G.Incides v), Finset.card_map]
  rfl

theorem onEdges_degree_le (s : Finset E) (v : V) : (G.onEdges s).degree v ≤ G.degree v := by
  rw [G.onEdges_degree]
  exact Finset.card_le_card Finset.inter_subset_left

theorem onEdges_insideEdges_card (s : Finset E) (S : Finset V) :
    ((G.onEdges s).insideEdges S).card = (G.insideEdges S ∩ s).card := by
  unfold insideEdges
  rw [← map_filter_subtype s (fun e => G.tail e ∈ S ∧ G.head e ∈ S), Finset.card_map]
  rfl

theorem onEdges_oddCapacity (s : Finset E) {q : ℕ} (hG : G.OddCapacity q) :
    (G.onEdges s).OddCapacity q := by
  intro S hS
  rw [G.onEdges_insideEdges_card]
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_left)).trans (hG S hS)

theorem onEdges_multiplicity (s : Finset E) (u v : V) :
    (G.onEdges s).multiplicity u v = (G.edgesBetween u v ∩ s).card := by
  unfold multiplicity edgesBetween
  rw [← map_filter_subtype s (G.HasEndpoints u v), Finset.card_map]
  rfl

theorem onEdges_multiplicity_le (s : Finset E) (u v : V) :
    (G.onEdges s).multiplicity u v ≤ G.multiplicity u v := by
  rw [G.onEdges_multiplicity]
  exact Finset.card_le_card Finset.inter_subset_left

theorem onEdges_maxDegree_le [Fintype V] (s : Finset E) : (G.onEdges s).maxDegree ≤ G.maxDegree :=
  ((G.onEdges s).maxDegree_le_iff _).mpr fun v =>
    (G.onEdges_degree_le s v).trans (G.degree_le_maxDegree v)

theorem onEdges_maxMultiplicity_le [Fintype V] (s : Finset E) :
    (G.onEdges s).maxMultiplicity ≤ G.maxMultiplicity :=
  ((G.onEdges s).maxMultiplicity_le_iff _).mpr fun u v =>
    (G.onEdges_multiplicity_le s u v).trans (G.multiplicity_le_maxMultiplicity u v)

omit [DecidableEq V] [DecidableEq E] in
/-- Remove one colour class and renumber the remaining colours. -/
theorem onEdges_off_last_color {q : ℕ} {c : E → Fin (q + 1)} (hc : G.ProperColoring c) :
    (G.onEdges (Finset.univ.filter fun e => c e ≠ Fin.last q)).EdgeColorable q := by
  let s : Finset E := Finset.univ.filter fun e => c e ≠ Fin.last q
  have hlt (e : ↥s) : (c e).val < q := by
    have hne : c e ≠ Fin.last q := (Finset.mem_filter.mp e.property).2
    have hle : (c e).val ≤ q := Nat.le_of_lt_succ (c e).isLt
    exact lt_of_le_of_ne hle (fun he => hne (Fin.ext he))
  refine ⟨fun e => ⟨(c e).val, hlt e⟩, ?_⟩
  intro e f hne hadj hcol
  exact hc (fun h => hne (Subtype.ext h)) hadj (Fin.ext (congrArg (fun x : Fin q => x.val) hcol))

private theorem degree_loss_le_one {q : ℕ} {c : E → Fin (q + 1)} (hc : G.ProperColoring c)
    {s : Finset E} (hs : (Finset.univ.filter fun e => c e ≠ Fin.last q) ⊆ s) (v : V) :
    G.degree v ≤ (G.onEdges s).degree v + 1 := by
  have hlast (e : E) (he : e ∉ s) : c e = Fin.last q := by
    by_contra h
    exact he (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hloss : (G.incidentEdges v \ s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    by_contra hne
    obtain ⟨hei, hes⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hfi, hfs⟩ := Finset.mem_sdiff.mp hf
    exact hc hne ⟨v, G.mem_incidentEdges.mp hei, G.mem_incidentEdges.mp hfi⟩
      ((hlast e hes).trans (hlast f hfs).symm)
  rw [G.onEdges_degree, degree, ← Finset.card_sdiff_add_card_inter (G.incidentEdges v) s]
  exact (Nat.add_le_add_right hloss _).trans_eq (Nat.add_comm _ _)

omit [DecidableEq V] in
/-- A minimum-cardinality uncolourable enlargement after deleting a colour. -/
theorem exists_critical_onEdges {q : ℕ} {s₀ : Finset E} (h₀ : (G.onEdges s₀).EdgeColorable q)
    (hG : ¬G.EdgeColorable q) :
    ∃ s : Finset E, ∃ e ∈ s, s₀ ⊆ s ∧ e ∉ s₀ ∧
      ¬(G.onEdges s).EdgeColorable q ∧ (G.onEdges (s.erase e)).EdgeColorable q := by
  classical
  let P (k : ℕ) : Prop := ∃ s : Finset E, s₀ ⊆ s ∧ s.card = k ∧ ¬(G.onEdges s).EdgeColorable q
  have hP : ∃ k, P k := ⟨(Finset.univ : Finset E).card, Finset.univ, Finset.subset_univ _, rfl,
    fun h => hG ((G.onEdges_univ_colorable_iff q).mp h)⟩
  obtain ⟨s, hsub, hcard, hfail⟩ := Nat.find_spec hP
  have hnot : ¬s ⊆ s₀ := fun h => hfail (G.onEdges_colorable_of_subset h h₀)
  obtain ⟨e, he, he₀⟩ := Finset.not_subset.mp hnot
  refine ⟨s, e, he, hsub, he₀, hfail, ?_⟩
  by_contra herase
  have hsuberase : s₀ ⊆ s.erase e := by
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun h => he₀ (h ▸ hf), hsub hf⟩
  have hmin := Nat.find_min' hP ⟨s.erase e, hsuberase, rfl, herase⟩
  rw [← hcard] at hmin
  exact (Finset.card_erase_lt_of_mem he).not_ge hmin

/-- The first failing spanning subgraph obtained by deleting one colour and
adding back edge copies, retaining each vertex's degree up to a loss of one. -/
theorem exists_first_failing_prefix {q : ℕ} (hplus : G.EdgeColorable (q + 1))
    (hG : ¬G.EdgeColorable q) :
    ∃ s : Finset E, ∃ e ∈ s, ¬(G.onEdges s).EdgeColorable q ∧
      (G.onEdges (s.erase e)).EdgeColorable q ∧
      ∀ v, G.degree v ≤ (G.onEdges s).degree v + 1 := by
  obtain ⟨c, hc⟩ := hplus
  obtain ⟨s, e, he, hsub, _, hfail, hdel⟩ :=
    G.exists_critical_onEdges (G.onEdges_off_last_color hc) hG
  exact ⟨s, e, he, hfail, hdel, G.degree_loss_le_one hc hsub⟩

end FiniteEdges

section ReservedBlock

variable [Fintype E] [DecidableEq V]

/-- The induced multigraph on a vertex set, retaining all internal edge copies. -/
def induce (S : Finset V) : Multigraph ↥S ↥(G.insideEdges S) where
  tail e := ⟨G.tail e, (G.mem_insideEdges.mp e.property).1⟩
  head e := ⟨G.head e, (G.mem_insideEdges.mp e.property).2⟩
  loopless e := fun he => G.loopless e (congrArg (fun v : ↥S => v.val) he)

def induceEmbedding (S : Finset V) : (G.induce S).Embedding G where
  vertex := Function.Embedding.subtype (fun v => v ∈ S)
  edge := Function.Embedding.subtype (fun e => e ∈ G.insideEdges S)
  tail_eq _ := rfl
  head_eq _ := rfl

@[simp] theorem induce_order (S : Finset V) : (G.induce S).order = S.card :=
  Fintype.card_coe S

variable [DecidableEq E]

theorem induce_degree (S : Finset V) (v : ↥S) :
    (G.induce S).degree v = (G.incidentEdges v.val ∩ G.insideEdges S).card := by
  unfold degree incidentEdges
  rw [← map_filter_subtype (G.insideEdges S) (G.Incides v.val), Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e _
  simp only [Incides, induce, Subtype.ext_iff]

theorem induce_multiplicity (S : Finset V) (u v : ↥S) :
    (G.induce S).multiplicity u v = G.multiplicity u.val v.val := by
  unfold multiplicity edgesBetween
  have hsub : (Finset.univ.filter (G.HasEndpoints u.val v.val)) ⊆ G.insideEdges S := by
    intro e he
    apply G.mem_insideEdges.mpr
    rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨ht ▸ u.property, hh ▸ v.property⟩
    · exact ⟨ht ▸ v.property, hh ▸ u.property⟩
  rw [← Finset.inter_eq_left.mpr hsub, ← map_filter_subtype (G.insideEdges S), Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e _
  simp only [HasEndpoints, induce, Subtype.ext_iff]

/-- Remove the edges internal to the reserved block `S`, retaining all vertices. -/
def withoutInside (S : Finset V) : Multigraph V ↥((G.insideEdges S)ᶜ) :=
  G.onEdges ((G.insideEdges S)ᶜ)

theorem withoutInside_degree_of_notMem (S : Finset V) (v : V) (hv : v ∉ S) :
    (G.withoutInside S).degree v = G.degree v := by
  unfold withoutInside
  rw [G.onEdges_degree, degree, Finset.inter_eq_left.mpr]
  intro e he
  apply Finset.mem_compl.mpr
  intro hi
  obtain ⟨ht, hh⟩ := G.mem_insideEdges.mp hi
  rcases G.mem_incidentEdges.mp he with he | he
  · exact hv (he ▸ ht)
  · exact hv (he ▸ hh)

theorem withoutInside_degree_of_mem [Fintype V] (S : Finset V) (v : V) (hv : v ∈ S) :
    (G.withoutInside S).degree v = (G.incidentEdges v ∩ G.cutEdges S).card := by
  unfold withoutInside
  rw [G.onEdges_degree]
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_inter, G.mem_incidentEdges, Finset.mem_compl, G.mem_insideEdges,
    G.mem_cutEdges]
  rcases Decidable.em (G.tail e ∈ S) with ht | ht <;>
    rcases Decidable.em (G.head e ∈ S) with hh | hh <;> simp [ht, hh]
  rintro (he | he) <;> exact False.elim (by first | exact ht (he.symm ▸ hv) | exact hh (he.symm ▸ hv))

theorem withoutInside_univ_colorable [Fintype V] (q : ℕ) :
    (G.withoutInside (Finset.univ : Finset V)).EdgeColorable q := by
  let _ : IsEmpty ↥((G.insideEdges (Finset.univ : Finset V))ᶜ) :=
    ⟨fun e => Finset.mem_compl.mp e.property (G.mem_insideEdges.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩)⟩
  exact (G.withoutInside Finset.univ).edgeColorable_of_isEmpty q

end ReservedBlock

end Stiebitz.Multigraph
