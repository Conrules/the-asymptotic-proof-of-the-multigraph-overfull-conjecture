import StiebitzOverfull.RegularPaletteEstimates

/-! The balancing operation used in §3, on the actual edge copies of a partial
colouring. A partition keeps signed sides, unsigned blocks, and saturated vertices. -/

namespace Stiebitz

open Finset
open scoped BigOperators Classical

namespace BalancePartition

variable {V : Type} [Fintype V] {p h : ℕ}

def signedSide (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (i : Fin p) (s : Bool) : Finset V :=
  univ.filter fun v => part v = some (.inl (i, s))

def signedBlock (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (i : Fin p) : Finset V :=
  univ.filter fun v => ∃ s, part v = some (.inl (i, s))

def plainBlock (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (j : Fin h) : Finset V :=
  univ.filter fun v => part v = some (.inr j)

end BalancePartition

open BalancePartition

/-- The exact recolouring lemma used for the signed and unsigned blocks in §3.
The conclusion fixes the signed coverage differences, preserves all recorded
parities, and bounds the spread of colour sizes. -/
def ColourClassBalancing : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] {G : Multigraph V E} {A : Finset E} {q p h : ℕ}
    (C : G.ColouringOn A q) (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (d : Fin p → ℤ),
    (∀ v, part v = none → ∀ a, a ∈ C.coloursAt v) →
    (∀ i a b, C.coveredCount a (signedBlock part i) % 2 = C.coveredCount b (signedBlock part i) % 2) →
    (∀ j a b, C.coveredCount a (plainBlock part j) % 2 = C.coveredCount b (plainBlock part j) % 2) →
    (∀ i a, Even ((C.coveredCount a (signedSide part i true) : ℤ) -
      C.coveredCount a (signedSide part i false) - d i)) →
    (∀ i, ∑ a, ((C.coveredCount a (signedSide part i true) : ℤ) -
      C.coveredCount a (signedSide part i false)) = (q : ℤ) * d i) →
    ∃ D : G.ColouringOn A q,
      (∀ v, part v = none → ∀ a, a ∈ D.coloursAt v) ∧
      (∀ i a, D.coveredCount a (signedBlock part i) % 2 = C.coveredCount a (signedBlock part i) % 2) ∧
      (∀ j a, D.coveredCount a (plainBlock part j) % 2 = C.coveredCount a (plainBlock part j) % 2) ∧
      (∀ i a, (D.coveredCount a (signedSide part i true) : ℤ) -
        D.coveredCount a (signedSide part i false) = d i) ∧
      ∀ a b, D.edgeCount a ≤ D.edgeCount b + (2 * p + h)

namespace Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V]
  {G : Multigraph V E} {A : Finset E} {q : ℕ}

omit [Fintype V] in
theorem ColouringOn.coverage_of_full_degree (C : G.ColouringOn A q) {v : V}
    (h : (G.onEdges A).degree v = q) (i : Fin q) : i ∈ C.coloursAt v := by
  have hc := (C.card_coloursAt v).trans h
  rw [Finset.eq_univ_of_card _ (hc.trans (Fintype.card_fin q).symm)]
  exact Finset.mem_univ i

omit [Fintype V] in
theorem ColouringOn.coveredCount_union (C : G.ColouringOn A q) (i : Fin q) {S T : Finset V}
    (h : Disjoint S T) : C.coveredCount i (S ∪ T) = C.coveredCount i S + C.coveredCount i T := by
  unfold ColouringOn.coveredCount
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

omit [Fintype V] in
theorem ColouringOn.coveredCount_le_of_subset (C : G.ColouringOn A q) (i : Fin q) {S T : Finset V}
    (h : S ⊆ T) : C.coveredCount i S ≤ C.coveredCount i T :=
  card_le_card (filter_subset_filter _ h)

/-- Saturation outside a shore fixes the common parity of its coverage counts. -/
theorem ColouringOn.coveredCount_parity_of_saturated_compl (C : G.ColouringOn A q) (S : Finset V)
    (h : ∀ v ∉ S, ∀ i : Fin q, i ∈ C.coloursAt v) (a b : Fin q) :
    C.coveredCount a S % 2 = C.coveredCount b S % 2 := by
  have hs (i : Fin q) : C.coveredCount i S + Sᶜ.card = 2 * C.edgeCount i := by
    have heq : C.coveredCount i Sᶜ = Sᶜ.card := by
      unfold ColouringOn.coveredCount
      rw [filter_eq_self.mpr (fun v hv => h v (mem_compl.mp hv) i)]
    simpa only [heq, C.coveredCount_univ] using C.coveredCount_add_compl i S
  have ha := hs a
  have hb := hs b
  omega

end Multigraph

end Stiebitz
