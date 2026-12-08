import StiebitzOverfull.PaletteInterfaces

/-! Disjoint colour buckets and assembly after the layer degree repairs. -/

open Finset

namespace Stiebitz

variable {q r : ℕ}

/-- Pull a prescribed palette back along the injection presenting a colour bucket. -/
def restrictPalette (bucket : Fin r ↪ Fin q) (P : Finset (Fin q)) : Finset (Fin r) :=
  univ.filter (fun i => bucket i ∈ P)

@[simp] theorem mem_restrictPalette {bucket : Fin r ↪ Fin q} {P : Finset (Fin q)} {i : Fin r} :
    i ∈ restrictPalette bucket P ↔ bucket i ∈ P := by simp [restrictPalette]

theorem map_restrictPalette (bucket : Fin r ↪ Fin q) (P : Finset (Fin q)) :
    (restrictPalette bucket P).map bucket = P ∩ univ.map bucket := by
  ext i
  simp only [mem_map, mem_restrictPalette, mem_inter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hj, j, rfl⟩
  · rintro ⟨hi, j, rfl⟩
    exact ⟨j, hi, rfl⟩

theorem card_missing_restrict_le (bucket : Fin r ↪ Fin q) (P : Finset (Fin q)) :
    (restrictPalette bucket P)ᶜ.card ≤ Pᶜ.card := by
  rw [← Finset.card_map bucket]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
  exact Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp hj) (mem_restrictPalette.mpr h))

variable {V : Type} [Fintype V] [DecidableEq V]

theorem PaletteColourConditions.restrict {P : V → Finset (Fin q)} {bound : ℝ}
    {K : PaletteGeometry V} (h : PaletteColourConditions P bound K) (bucket : Fin r ↪ Fin q) :
    PaletteColourConditions (fun v => restrictPalette bucket (P v)) bound K := by
  cases K
  case ordinary =>
    intro i
    simpa only [mem_restrictPalette] using h (bucket i)
  case bipartite A =>
    intro i
    simpa only [mem_restrictPalette] using h (bucket i)

namespace Multigraph

variable {E : Type} {G : Multigraph V E} {A : Finset E}

omit [Fintype V] in
theorem ColouringOn.coloursAt_transport {B : Finset E} (h : A = B)
    (C : G.ColouringOn A q) (v : V) : (h ▸ C : G.ColouringOn B q).coloursAt v = C.coloursAt v := by
  subst B
  rfl

def ColouringOn.useBucket (C : G.ColouringOn A r) (bucket : Fin r ↪ Fin q) :
    G.ColouringOn A q where
  colour e := bucket (C.colour e)
  proper := by
    intro e f hne hadj heq
    exact C.proper hne hadj (bucket.injective heq)

omit [Fintype V] in
theorem ColouringOn.coloursAt_useBucket (C : G.ColouringOn A r) (bucket : Fin r ↪ Fin q) (v : V) :
    (C.useBucket bucket).coloursAt v = (C.coloursAt v).map bucket := by
  ext i
  simp only [ColouringOn.mem_coloursAt, mem_map]
  constructor
  · rintro ⟨e, he, hei⟩
    exact ⟨C.colour e, ⟨e, he, rfl⟩, hei⟩
  · rintro ⟨j, ⟨e, he, hej⟩, rfl⟩
    exact ⟨e, he, congrArg bucket hej⟩

variable [DecidableEq E]

omit [Fintype V] in
/-- Merge a finite family of disjoint groups of edges, preserving the exact
    per-vertex colour unions when the groups' palettes are pairwise disjoint. -/
theorem ColouringOn.exists_exact_union {I : Type} [DecidableEq I]
    (T : Finset I) (parts : I → Finset E) (C : ∀ i, G.ColouringOn (parts i) q)
    (hedge : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (parts i) (parts j))
    (hcolour : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ v, Disjoint ((C i).coloursAt v) ((C j).coloursAt v)) :
    ∃ D : G.ColouringOn (T.biUnion parts) q, ∀ v, D.coloursAt v = T.biUnion fun i => (C i).coloursAt v := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      have hfalse (e : ↥((∅ : Finset I).biUnion parts)) : False := by simpa using e.property
      refine ⟨⟨fun e => (hfalse e).elim, fun {e} => (hfalse e).elim⟩, fun v => ?_⟩
      ext i
      simp only [ColouringOn.mem_coloursAt, biUnion_empty, notMem_empty, iff_false]
      rintro ⟨e, _⟩
      exact hfalse e
  | @insert i T hi ih =>
      obtain ⟨D, hD⟩ := ih (fun j hj k hk hne => hedge j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne)
        (fun j hj k hk hne => hcolour j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne)
      rw [biUnion_insert]
      have hd : Disjoint (parts i) (T.biUnion parts) := by
        refine Finset.disjoint_left.mpr ?_
        intro e he hT
        obtain ⟨j, hj, hje⟩ := Finset.mem_biUnion.mp hT
        exact Finset.disjoint_left.mp (hedge i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (fun h => hi (h ▸ hj))) he hje
      have hpal (v : V) : Disjoint ((C i).coloursAt v) (D.coloursAt v) := by
        rw [hD v]
        refine Finset.disjoint_left.mpr ?_
        intro a ha hT
        obtain ⟨j, hj, hja⟩ := Finset.mem_biUnion.mp hT
        exact Finset.disjoint_left.mp (hcolour i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (fun h => hi (h ▸ hj)) v) ha hja
      refine ⟨(C i).merge D hd hpal, fun v => ?_⟩
      rw [(C i).coloursAt_merge, hD v, biUnion_insert]

variable [Fintype E]

omit [Fintype V] in
/-- The last step of both Appendix A palette proofs. The local layer colourings
    realise the restrictions, so merging them realises the original prescriptions. -/
theorem exactPalette_of_bucketLayers {I : Type} [Fintype I] [DecidableEq I]
    (P : V → Finset (Fin q)) (parts : I → Finset E) (width : I → ℕ)
    (bucket : ∀ i, Fin (width i) ↪ Fin q)
    (hcover : univ.biUnion parts = (univ : Finset E))
    (hedge : ∀ i j, i ≠ j → Disjoint (parts i) (parts j))
    (hpalette : ∀ v a, a ∈ P v → ∃ i, a ∈ (univ : Finset (Fin (width i))).map (bucket i))
    (hdisj : ∀ i j, i ≠ j → Disjoint ((univ : Finset (Fin (width i))).map (bucket i))
      ((univ : Finset (Fin (width j))).map (bucket j)))
    (localColour : ∀ i, G.ColouringOn (parts i) (width i))
    (hexact : ∀ i v, (localColour i).coloursAt v = restrictPalette (bucket i) (P v)) :
    G.ExactPaletteColourable P := by
  let C (i : I) := (localColour i).useBucket (bucket i)
  have hpal (i : I) (v : V) : (C i).coloursAt v = P v ∩ univ.map (bucket i) := by
    simp only [C, ColouringOn.coloursAt_useBucket, hexact, map_restrictPalette]
  have hcomp (i : I) (_ : i ∈ univ) (j : I) (_ : j ∈ univ) (hij : i ≠ j) (v : V) :
      Disjoint ((C i).coloursAt v) ((C j).coloursAt v) := by
    rw [hpal, hpal]
    exact (hdisj _ _ hij).mono inter_subset_right inter_subset_right
  obtain ⟨D, hD⟩ := ColouringOn.exists_exact_union (G := G) (univ : Finset I) parts C
    (fun i _ j _ hne => hedge i j hne) hcomp
  have hp (v : V) : (D.coloursAt v) = P v := by
    rw [hD v]
    ext a
    simp only [mem_biUnion, mem_univ, true_and, hpal, mem_inter]
    exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => let ⟨i, hi⟩ := hpalette v a ha; ⟨i, ha, hi⟩⟩
  exact ⟨hcover ▸ D, fun v => (ColouringOn.coloursAt_transport hcover D v).trans (hp v)⟩

end Multigraph

end Stiebitz
