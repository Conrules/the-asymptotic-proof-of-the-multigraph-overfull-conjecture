import StiebitzOverfull.BoundaryLeaves
import StiebitzOverfull.Critical

namespace Stiebitz.Multigraph

open Finset

variable {V E L : Type} (G : Multigraph V E)

variable [Fintype V] [DecidableEq V] [Fintype E]

private theorem cutEdges_restrict_map (keep : Finset E) (S : Finset V)
    (h : G.cutEdges S ⊆ keep) :
    ((G.onEdges keep).cutEdges S).map (Function.Embedding.subtype _) = G.cutEdges S := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := mem_map.mp he
    exact G.mem_cutEdges.mpr ((G.onEdges keep).mem_cutEdges.mp hf)
  · intro he
    exact mem_map.mpr ⟨⟨e, h he⟩, (G.onEdges keep).mem_cutEdges.mpr (G.mem_cutEdges.mp he), rfl⟩

theorem cut_card_restrict (keep : Finset E) (S : Finset V) (h : G.cutEdges S ⊆ keep) :
    ((G.onEdges keep).cutEdges S).card = (G.cutEdges S).card := by
  rw [← G.cutEdges_restrict_map keep S h, card_map]

theorem cutDegree_restrict (keep : Finset E) (S : Finset V) (h : G.cutEdges S ⊆ keep) (v : V) :
    (G.onEdges keep).cutDegree S v = G.cutDegree S v := by
  classical
  let T := ((G.onEdges keep).cutEdges S).filter ((G.onEdges keep).Incides v)
  have hs : T.map (Function.Embedding.subtype _) = (G.cutEdges S).filter (G.Incides v) := by
    ext e
    constructor
    · intro he
      obtain ⟨f, hf, rfl⟩ := mem_map.mp he
      exact mem_filter.mpr ⟨G.mem_cutEdges.mpr ((G.onEdges keep).mem_cutEdges.mp (mem_filter.mp hf).1),
        (mem_filter.mp hf).2⟩
    · intro he
      obtain ⟨hc, hi⟩ := mem_filter.mp he
      refine mem_map.mpr ⟨⟨e, h hc⟩, ?_, rfl⟩
      exact mem_filter.mpr ⟨(G.onEdges keep).mem_cutEdges.mpr (G.mem_cutEdges.mp hc), hi⟩
  change T.card = _
  unfold cutDegree
  rw [← hs, card_map]

omit [Fintype V] [DecidableEq V] in
/-- Boundary edges exclude each edge internal to a tagged block. Vertices
tagged `none` are not part of any block. -/
noncomputable def boundaryCopies (labels : V → Option L) : Finset E := by
  classical exact univ.filter (fun e => ¬ ∃ i, labels (G.tail e) = some i ∧ labels (G.head e) = some i)

omit [Fintype V] [DecidableEq V] in
noncomputable def boundaryGraph (labels : V → Option L) := G.onEdges (G.boundaryCopies labels)

theorem cut_subset_boundaryCopies (labels : V → Option L) (S : Finset V)
    (hwhole : ∀ u v i, labels u = some i → labels v = some i → (u ∈ S ↔ v ∈ S)) :
    G.cutEdges S ⊆ G.boundaryCopies labels := by
  classical
  intro e he
  simp only [boundaryCopies, mem_filter, mem_univ, true_and]
  rintro ⟨i, ht, hh⟩
  have hw := hwhole (G.tail e) (G.head e) i ht hh
  rcases G.mem_cutEdges.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hb (hw.mp ha)
  · exact ha (hw.mpr hb)

/-- Removing all edges internal to blocks leaves cuts and endpoint cut
degrees unchanged when the shore takes each block whole. -/
theorem boundaryGraph_cut_identities (labels : V → Option L) (S : Finset V)
    (hwhole : ∀ u v i, labels u = some i → labels v = some i → (u ∈ S ↔ v ∈ S)) :
    ((G.boundaryGraph labels).cutEdges S).card = (G.cutEdges S).card ∧
      ∀ v, (G.boundaryGraph labels).cutDegree S v = G.cutDegree S v := by
  have h := G.cut_subset_boundaryCopies labels S hwhole
  exact ⟨G.cut_card_restrict _ _ h, G.cutDegree_restrict _ _ h⟩

variable [DecidableEq E]

/-- The two boundary cut inequalities after adding the prescribed leaf
edges and deleting edge copies internal to a block. The shore excludes
the leaf label and therefore consists entirely of original vertices. -/
theorem privateLeafBoundary_cut_bounds {q : ℕ} (O : Finset V) (hd : G.maxDegree ≤ q)
    (hoc : G.OddCapacity q) {U : Finset V} (hU : U ⊆ O)
    (labels : (V ⊕ G.PrivateLeaves q O) → Option L)
    (hwhole : ∀ u v i, labels u = some i → labels v = some i →
      (u ∈ oldLift U (G.PrivateLeaves q O) ↔ v ∈ oldLift U (G.PrivateLeaves q O))) :
    let J := (G.withPrivateLeaves q O).boundaryGraph labels
    let S := oldLift U (G.PrivateLeaves q O)
    (Odd U.card → q ≤ (J.cutEdges S).card) ∧
      (Even U.card → ∀ w, 2 * J.cutDegree S w ≤ (J.cutEdges S).card) := by
  have hcut := (G.withPrivateLeaves q O).boundaryGraph_cut_identities labels _ hwhole
  dsimp only
  constructor
  · intro hodd
    rw [hcut.1]
    exact G.withPrivateLeaves_odd_cut_bound O hd hoc hU hodd
  · intro heven w
    rw [hcut.1, hcut.2 w]
    exact G.withPrivateLeaves_twice_cutDegree_le O hd hoc hU heven w

end Stiebitz.Multigraph
