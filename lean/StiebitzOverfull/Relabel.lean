import StiebitzOverfull.OverfullSets

/-! Relabel the finite vertex and edge-copy types without changing any counts. -/

open Finset

namespace Stiebitz.Multigraph

variable {V E W F : Type} (G : Multigraph V E) (vmap : V ≃ W) (emap : E ≃ F)

def relabel : Multigraph W F where
  tail e := vmap (G.tail (emap.symm e))
  head e := vmap (G.head (emap.symm e))
  loopless e h := G.loopless (emap.symm e) (vmap.injective h)

@[simp] theorem relabel_incides (v : V) (e : E) :
    (G.relabel vmap emap).Incides (vmap v) (emap e) ↔ G.Incides v e := by
  simp [Incides, relabel]

@[simp] theorem relabel_hasEndpoints (u v : V) (e : E) :
    (G.relabel vmap emap).HasEndpoints (vmap u) (vmap v) (emap e) ↔ G.HasEndpoints u v e := by
  simp [HasEndpoints, relabel]

def relabelEmbedding : G.Embedding (G.relabel vmap emap) where
  vertex := vmap.toEmbedding
  edge := emap.toEmbedding
  tail_eq e := by simp [relabel]
  head_eq e := by simp [relabel]

theorem factorization_of_relabel {q : ℕ} (h : (G.relabel vmap emap).OneFactorization q) :
    G.OneFactorization q := by
  obtain ⟨c, hc, hall⟩ := h
  refine ⟨c ∘ emap, (G.relabelEmbedding vmap emap).properColoring hc, ?_⟩
  intro v i
  obtain ⟨f, hf, hfi⟩ := hall (vmap v) i
  obtain ⟨e, rfl⟩ := emap.surjective f
  exact ⟨e, (G.relabel_incides vmap emap v e).mp hf, hfi⟩

variable [DecidableEq V] [DecidableEq W] [Fintype E] [Fintype F]

theorem relabel_degree (v : V) : (G.relabel vmap emap).degree (vmap v) = G.degree v := by
  unfold degree
  rw [← Finset.card_map emap.toEmbedding]
  congr 1
  ext f
  obtain ⟨e, rfl⟩ := emap.surjective f
  simp [G.relabel_incides]

theorem relabel_multiplicity (u v : V) :
    (G.relabel vmap emap).multiplicity (vmap u) (vmap v) = G.multiplicity u v := by
  unfold multiplicity
  rw [← Finset.card_map emap.toEmbedding]
  congr 1
  ext f
  obtain ⟨e, rfl⟩ := emap.surjective f
  simp [G.relabel_hasEndpoints]

theorem relabel_insideEdges (S : Finset V) :
    (G.relabel vmap emap).insideEdges (S.map vmap.toEmbedding) = (G.insideEdges S).map emap.toEmbedding := by
  ext f
  obtain ⟨e, rfl⟩ := emap.surjective f
  simp [relabel]

theorem relabel_oddCapacity {q : ℕ} (h : G.OddCapacity q) : (G.relabel vmap emap).OddCapacity q := by
  intro A hA
  let S := A.map vmap.symm.toEmbedding
  have heq : S.map vmap.toEmbedding = A := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      simpa using hy
    · intro hw
      exact Finset.mem_map.mpr ⟨vmap.symm w, Finset.mem_map.mpr ⟨w, hw, rfl⟩,
        vmap.apply_symm_apply w⟩
  have hS : Odd S.card := by simpa [S] using hA
  rw [← heq, G.relabel_insideEdges, Finset.card_map, Finset.card_map]
  exact h S hS

end Stiebitz.Multigraph
