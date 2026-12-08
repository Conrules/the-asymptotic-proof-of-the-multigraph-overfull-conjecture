import Upstream.BoundaryCircuitBridge
import StiebitzOverfull.PaletteParity
import Overfull.FiveCircuitInventory
import Overfull.V64BoundaryCompletionParity

/-! Assign colours to the compatible circuits and read their parity back on
the literal graph of real edge copies. -/

open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 1200000

namespace Stiebitz.Multigraph

open Overfull ContractCircuit

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype L]
  (G : Multigraph V E) (label : V → L) {q : ℕ}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype L] in
private theorem boundaryCircuit_inventory {A : System L V E} {all : Finset E}
    (cs : List (Circuit A)) (hcs : (cs.map Circuit.edges).sum = all.val) :
    (∀ e ∈ all, ∃ i : Fin cs.length, e ∈ (cs.get i).edges) ∧
    ∀ i j : Fin cs.length, ∀ e, e ∈ (cs.get i).edges → e ∈ (cs.get j).edges → i = j := by
  have hsum : FiveInventory.bag A cs + (∅ : Finset E).val = all.val := by
    simpa [FiveInventory.bag] using hcs
  obtain ⟨hcov, huniq, _⟩ := FiveInventory.all_owners A cs all ∅ hsum
  exact ⟨fun e he => (hcov e he).resolve_left (notMem_empty e), huniq⟩

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype L] in
private theorem incidence_degree_filter {real : Finset E} {d : ℕ}
    (hdegree : ∀ v : V, (real.filter (G.Incides v)).card ≤ d) (p : L × V) :
    (real.filter (ColorCircuits.Hits (G.boundaryCircuitSystem label) p)).card ≤ d := by
  refine (card_le_card ?_).trans (hdegree p.2)
  intro e he
  obtain ⟨he, hp⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, G.boundaryCircuit_hits_incides label p e hp⟩

omit [Fintype L] in
/-- A selected colour's parity on each contracted label equals the cut
parity of the auxiliary edges on its assigned circuits. The real-edge
assignment is proper at the actual endpoints. -/
theorem boundaryCircuit_recolouring_parity {I : Type} [Fintype I]
    (cs : I → Circuit (G.boundaryCircuitSystem label)) (real : Finset E)
    (paint : I → Fin q) (edgeColour : real → Fin q)
    (unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j)
    (cover : ∀ e ∈ real, ∃ i, e ∈ (cs i).edges)
    (hpaint : ColorCircuits.Realizes (G.boundaryCircuitSystem label) real cs paint edgeColour) :
    ∃ C : G.ColouringOn real q, C.colour = edgeColour ∧ ∀ x ℓ,
      (((univ.filter (fun v => label v = ℓ)).filter (fun v => x ∈ C.coloursAt v)).card : ℤ) % 2 =
        slack (G.boundaryCircuitSystem label)
          ((univ.filter fun i => paint i = x).val.map
            fun i => (cs i).edges.filter fun e => e ∉ real).sum
          (atLabel ℓ) (fun _ => false) % 2 := by
  let C : G.ColouringOn real q := ⟨edgeColour, by
    intro e f hne hjoin heq
    obtain ⟨v, he, hf⟩ := hjoin
    exact hne (hpaint.2 e f (label v, v)
      ((G.boundaryCircuit_hits label v e).mpr he)
      ((G.boundaryCircuit_hits label v f).mpr hf) heq)⟩
  refine ⟨C, rfl, ?_⟩
  intro x ℓ
  let T : Finset V := univ.filter (fun v => label v = ℓ)
  let copies : Finset real := univ.filter (fun e : ↥real => edgeColour e = x)
  let forget : (↥real) ↪ E := Function.Embedding.subtype (fun e => e ∈ real)
  let A := copies.map forget
  have hslack := Overfull.V64.selectedColorParity L V E I (Fin q)
    (G.boundaryCircuitSystem label) cs real paint edgeColour unique cover hpaint x (atLabel ℓ)
  have hcopies : (univ.filter (fun e : ↥real => edgeColour e = x)) = copies := by
    ext e
    simp [copies]
  have hmap : (copies.val.map Subtype.val) = A.val := rfl
  have hleft : ((univ.filter (fun e : ↥real => edgeColour e = x)).val.map Subtype.val) = A.val :=
    (congrArg (fun B : Finset real => B.val.map Subtype.val) hcopies).trans hmap
  let Raux := ((univ.filter fun i => paint i = x).val.map
    fun i => (cs i).edges.filter fun e => e ∉ real).sum
  have hslack' : slack (G.boundaryCircuitSystem label) A.val (atLabel ℓ) (fun _ => false) % 2 =
      slack (G.boundaryCircuitSystem label) Raux (atLabel ℓ) (fun _ => false) % 2 := by
    convert hslack using 1
    · congr 2
      symm
      convert hleft using 2
      apply congrArg Finset.val
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · congr 2
      unfold Raux
      apply congrArg Multiset.sum
      apply Multiset.map_congr
      · apply congrArg Finset.val
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · intro i _
        ext e
        by_cases h : e ∉ real <;> simp [h]
  simp only [G.boundaryCircuit_slack, Bool.false_eq_true, filter_false, card_empty, Nat.cast_zero,
    mul_zero, sub_zero] at hslack'
  have hT : univ.filter (fun v => atLabel ℓ (label v) = true) = T := by
    ext v
    simp [T, atLabel]
  rw [hT] at hslack'
  let emb : ↥copies ↪ E := (Function.Embedding.subtype (fun e => e ∈ copies)).trans forget
  have hcut : ((C.colourGraph x).cutEdges T).map emb = G.cutEdges T ∩ A := by
    apply Finset.Subset.antisymm
    · intro e he
      obtain ⟨f, hf, rfl⟩ := mem_map.mp he
      apply mem_inter.mpr
      refine ⟨?_, mem_map.mpr ⟨f.val, f.property, rfl⟩⟩
      rw [G.mem_cutEdges]
      exact (C.colourGraph x).mem_cutEdges.mp hf
    · intro e he
      obtain ⟨hcut_e, hf⟩ := mem_inter.mp he
      change e ∈ copies.map forget at hf
      obtain ⟨f, hfCopy, heq⟩ := mem_map.mp hf
      subst e
      refine mem_map.mpr ⟨⟨f, hfCopy⟩, ?_, rfl⟩
      exact (C.colourGraph x).mem_cutEdges.mpr (G.mem_cutEdges.mp hcut_e)
  have hcard := congrArg Finset.card hcut
  rw [Finset.card_map] at hcard
  change (((T.filter (fun v => x ∈ C.coloursAt v)).card : ℤ) % 2) = _
  rw [C.card_covered, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcard]
  rw [show ∀ u v : ℤ, (2*u+v) % 2 = v % 2 by intro u v; omega]
  convert hslack' using 1

/-- Recolour a decomposed augmented boundary with one auxiliary type.
In addition to an exact proper colouring of the real copies, each selected
colour has one circuit of the auxiliary type and the exact coverage parity
given by its auxiliary copies. -/
theorem boundaryCircuit_colour_one (all real aux : Finset E)
    (dec : HasDecomposition (G.boundaryCircuitSystem label) all.val)
    (hsmall : Fintype.card L ≤ 5) (hreal : real ⊆ all) (haux : aux ⊆ all)
    (hport : ∃ p, ∀ e ∈ aux, ColorCircuits.Hits (G.boundaryCircuitSystem label) p e)
    (hauxCount : aux.card = q) (d s : ℕ) (hdegree : ∀ v, (real.filter (G.Incides v)).card ≤ d)
    (hs : s ≤ q) (hten : 10 * d < s) :
    ∃ (I : Type) (_ : Fintype I) (cs : I → Circuit (G.boundaryCircuitSystem label))
      (paint : I → Fin q) (C : G.ColouringOn real q),
      (∀ x, ∃! i, (∃ e ∈ aux, e ∈ (cs i).edges) ∧ paint i = x) ∧
      ∀ x ℓ, (((univ.filter (fun v => label v = ℓ)).filter (fun v => x ∈ C.coloursAt v)).card : ℤ) % 2 =
        slack (G.boundaryCircuitSystem label)
          ((univ.filter fun i => paint i = x).val.map
            fun i => (cs i).edges.filter fun e => e ∉ real).sum
          (atLabel ℓ) (fun _ => false) % 2 := by
  obtain ⟨cs, hcs⟩ := dec
  obtain ⟨cover, unique⟩ := boundaryCircuit_inventory cs hcs
  obtain ⟨paint, edgeColour, hpaint, htypes⟩ :=
    Overfull.V64.SelectedColors.color_circuits_one (C := Fin q)
      (G.boundaryCircuitSystem label) hsmall cs.get unique real aux
      (fun e he => cover e (hreal he)) hport (fun e he => cover e (haux he))
      (by simpa using hauxCount) d s (G.incidence_degree_filter label hdegree) (by simpa using hs) hten
  obtain ⟨C, _, hpar⟩ := G.boundaryCircuit_recolouring_parity label cs.get real paint edgeColour
    unique (fun e he => cover e (hreal he)) hpaint
  exact ⟨Fin cs.length, inferInstance, cs.get, paint, C, htypes, hpar⟩


/-- Recolour the case of two auxiliary types, once the retained separate
circuits have been included in the decomposition. The exact one-circuit
count for each type is the Hall conclusion. -/
theorem boundaryCircuit_colour_two {I : Type} [Fintype I]
    (cs : I → Circuit (G.boundaryCircuitSystem label)) (real aux₁ aux₂ : Finset E)
    (unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j)
    (cover : ∀ e ∈ real, ∃ i, e ∈ (cs i).edges)
    (hsmall : Fintype.card L ≤ 5)
    (notReal₁ : ∀ e ∈ aux₁, e ∉ real) (notReal₂ : ∀ e ∈ aux₂, e ∉ real)
    (port₁ : ∃ p, ∀ e ∈ aux₁, ColorCircuits.Hits (G.boundaryCircuitSystem label) p e)
    (port₂ : ∃ p, ∀ e ∈ aux₂, ColorCircuits.Hits (G.boundaryCircuitSystem label) p e)
    (on₁ : ∀ e ∈ aux₁, ∃ i, e ∈ (cs i).edges) (on₂ : ∀ e ∈ aux₂, ∃ i, e ∈ (cs i).edges)
    (card₁ : aux₁.card = q) (card₂ : aux₂.card = q) (d s : ℕ)
    (hdegree : ∀ v, (real.filter (G.Incides v)).card ≤ d) (hs : s ≤ q)
    (hsixteen : 16 * d < s)
    (hseparate : s ≤ (univ.filter fun i =>
      (∃ e ∈ aux₁, e ∈ (cs i).edges) ∧ ¬ ∃ e ∈ aux₂, e ∈ (cs i).edges).card) :
    ∃ (paint : I → Fin q) (C : G.ColouringOn real q),
      (∀ x, ∃! i, (∃ e ∈ aux₁, e ∈ (cs i).edges) ∧ paint i = x) ∧
      (∀ x, ∃! i, (∃ e ∈ aux₂, e ∈ (cs i).edges) ∧ paint i = x) ∧
      ∀ x ℓ, (((univ.filter (fun v => label v = ℓ)).filter (fun v => x ∈ C.coloursAt v)).card : ℤ) % 2 =
        slack (G.boundaryCircuitSystem label)
          ((univ.filter fun i => paint i = x).val.map
            fun i => (cs i).edges.filter fun e => e ∉ real).sum
          (atLabel ℓ) (fun _ => false) % 2 := by
  obtain ⟨paint, edgeColour, hpaint, htypes₁, htypes₂⟩ :=
    Overfull.V64.SelectedColors.color_circuits_two (C := Fin q) (G.boundaryCircuitSystem label)
      hsmall cs unique real aux₁ aux₂ cover notReal₁ notReal₂ port₁ port₂ on₁ on₂
      (by simpa using card₁) (by simpa using card₂) d s (G.incidence_degree_filter label hdegree)
      (by simpa only [Fintype.card_fin] using hs) hsixteen (by
        convert hseparate using 1
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  obtain ⟨C, _, hpar⟩ := G.boundaryCircuit_recolouring_parity label cs real paint edgeColour
    unique cover hpaint
  exact ⟨paint, C, htypes₁, htypes₂, hpar⟩

/-- With no auxiliary copies the compatible circuits can be coloured
properly with even coverage on every contracted label. -/
theorem boundaryCircuit_colour_none (real : Finset E)
    (dec : HasDecomposition (G.boundaryCircuitSystem label) real.val)
    (hsmall : Fintype.card L ≤ 5) (d s : ℕ)
    (hdegree : ∀ v, (real.filter (G.Incides v)).card ≤ d)
    (hs : s ≤ q) (hten : 10 * d < s) :
    ∃ C : G.ColouringOn real q, ∀ x ℓ,
      (((univ.filter (fun v => label v = ℓ)).filter (fun v => x ∈ C.coloursAt v)).card : ℤ) % 2 = 0 := by
  obtain ⟨cs, hcs⟩ := dec
  obtain ⟨cover, unique⟩ := boundaryCircuit_inventory cs hcs
  obtain ⟨paint, edgeColour, hpaint⟩ :=
    Overfull.V64.SelectedColors.color_circuits_none (C := Fin q)
      (G.boundaryCircuitSystem label) hsmall cs.get unique real cover d s
      (G.incidence_degree_filter label hdegree) (by simpa using hs) hten
  obtain ⟨C, _, hpar⟩ := G.boundaryCircuit_recolouring_parity label cs.get real paint edgeColour
    unique cover hpaint
  have hnd : (FiveInventory.bag (G.boundaryCircuitSystem label) cs).Nodup := by
    change ((cs.map Circuit.edges).sum).Nodup
    rw [hcs]
    exact real.nodup
  have erased (i : Fin cs.length) : ((cs.get i).edges.filter fun e => e ∉ real) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro e he
    have hmem := (FiveInventory.owner _ cs hnd e).mpr ⟨i, he, fun j hj => unique j i e hj he⟩
    change e ∈ (cs.map Circuit.edges).sum at hmem
    rw [hcs] at hmem
    exact not_not_intro hmem
  refine ⟨C, ?_⟩
  intro x ℓ
  let J : Finset (Fin cs.length) := univ.filter fun i => paint i = x
  have empty_aux : (J.val.map (fun i => (cs.get i).edges.filter fun e => e ∉ real)).sum = 0 := by
    have map_eq : J.val.map (fun i => (cs.get i).edges.filter fun e => e ∉ real) =
        J.val.map (fun _ => (0 : Multiset E)) := Multiset.map_congr rfl (fun i _ => erased i)
    rw [map_eq]
    simp
  have hp := hpar x ℓ
  change _ = slack (G.boundaryCircuitSystem label)
    (J.val.map fun i => (cs.get i).edges.filter fun e => e ∉ real).sum (atLabel ℓ) (fun _ => false) % 2 at hp
  rw [empty_aux] at hp
  simpa [slack] using hp

#audit_mathlib_axioms boundaryCircuit_recolouring_parity
#audit_mathlib_axioms boundaryCircuit_colour_one
#audit_mathlib_axioms boundaryCircuit_colour_two
#audit_mathlib_axioms boundaryCircuit_colour_none

end Stiebitz.Multigraph
