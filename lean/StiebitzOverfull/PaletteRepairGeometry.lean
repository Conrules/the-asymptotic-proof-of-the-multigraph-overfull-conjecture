import StiebitzOverfull.PaletteBisectionTree
import StiebitzOverfull.RegularBipartiteArithmetic
import StiebitzOverfull.PaletteIndexedRequests

/-! The palette geometry supplies the endpoint pairing constraints and
the bounds on the degree rows in both ordinary and bipartite blocks. -/

open Finset
open scoped BigOperators

namespace Stiebitz

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem PaletteGeometry.card_le_two_scale (K : PaletteGeometry V) :
    Fintype.card V ≤ 2 * K.scale := by
  cases K with
  | ordinary => simp only [PaletteGeometry.scale]; omega
  | bipartite A =>
    have eq := Finset.card_add_card_compl A
    change Fintype.card V ≤ 2 * max A.card Aᶜ.card
    omega

omit [DecidableEq E] in
theorem Multigraph.paletteBundleRow_card_le (G : Multigraph V E)
    (K : PaletteGeometry V) (h : K.respects G.simpleSupport.Adj) (v : V) :
    (G.paletteBundleRow v).card ≤ K.scale := by
  rw [Multigraph.paletteBundleRow, SimpleGraph.card_incidenceFinset_eq_degree]
  change (G.simpleSupport.neighborFinset v).card ≤ _
  cases K with
  | ordinary => exact card_le_univ _
  | bipartite A =>
    by_cases hv : v ∈ A
    · have sub : G.simpleSupport.neighborFinset v ⊆ Aᶜ := by
        intro u hu
        exact mem_compl.mpr ((h v u ((G.simpleSupport.mem_neighborFinset v u).mp hu)).mp hv)
      exact (card_le_card sub).trans (le_max_right _ _)
    · have sub : G.simpleSupport.neighborFinset v ⊆ A := by
        intro u hu
        exact (h u v (G.simpleSupport.adj_symm ((G.simpleSupport.mem_neighborFinset v u).mp hu))).mpr hv
      exact (card_le_card sub).trans (le_max_left _ _)

namespace PaletteRepair

variable {C : Type} [DecidableEq C]

omit [Fintype V] [DecidableEq V] in
theorem sum_layerPalette (P : V → Finset C) (bucket : Finset C) (shore : Finset V) :
    (∑ v ∈ shore, (layerPalette P bucket v).card) =
      ∑ c ∈ bucket, (shore.filter (fun v => c ∈ P v)).card := by
  have heq (v : V) : layerPalette P bucket v = bucket.filter (fun c => c ∈ P v) := by
    ext c
    simp [layerPalette, and_comm]
  simp_rw [heq, card_filter]
  rw [sum_comm]

/-- Shape of the total degree deficit that allows all its units to be paired. -/
def BalancedDeficit (K : PaletteGeometry V) (a : V → ℤ) : Prop :=
  match K with
  | .ordinary => Even (∑ v, a v)
  | .bipartite A => (∑ v ∈ A, a v) = ∑ v ∈ Aᶜ, a v

omit [DecidableEq E] in
theorem balanced_deficit_of_palette (G : Multigraph V E) (K : PaletteGeometry V)
    (geom : K.respects G.simpleSupport.Adj) {q : ℕ} (P : V → Finset (Fin q))
    (bound : ℝ) (hP : PaletteColourConditions P bound K) (bucket : Finset (Fin q)) :
    BalancedDeficit K (fun v => ((layerPalette P bucket v).card : ℤ) - G.degree v) := by
  cases K with
  | ordinary =>
    change Even (∑ v, (((layerPalette P bucket v).card : ℤ) - G.degree v))
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_layerPalette]
    have hpal : Even (∑ c ∈ bucket, (univ.filter (fun v => c ∈ P v)).card) := by
      classical
      induction bucket using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => rw [sum_insert hc]; exact (hP c).1.add ih
    have hdeg : Even (∑ v, G.degree v) := by
      rw [G.sum_degree_eq_twice_inside_add_cut]
      have hc : G.cutEdges univ = ∅ := by
        ext e
        simp [G.mem_cutEdges]
      rw [hc, card_empty, add_zero]
      exact even_two.mul_right _
    exact ((Int.even_coe_nat _).mpr hpal).sub ((Int.even_coe_nat _).mpr hdeg)
  | bipartite A =>
    change (∑ v ∈ A, (((layerPalette P bucket v).card : ℤ) - G.degree v)) =
      ∑ v ∈ Aᶜ, (((layerPalette P bucket v).card : ℤ) - G.degree v)
    simp_rw [sum_sub_distrib, ← Nat.cast_sum]
    have col := sum_congr (s₁ := bucket) rfl (fun c _ => (hP c).1)
    rw [sum_layerPalette, sum_layerPalette, col]
    have deg := G.sum_degree_eq_of_crossing A Aᶜ disjoint_compl_right (fun e _ => by
      have h : G.simpleSupport.Adj (G.tail e) (G.head e) :=
        Finset.card_pos.mpr ⟨e, G.mem_edgesBetween.mpr (Or.inl ⟨rfl, rfl⟩)⟩
      have oppose := geom _ _ h
      by_cases ht : G.tail e ∈ A
      · exact Or.inl ⟨ht, mem_compl.mpr (oppose.mp ht)⟩
      · have hh : G.head e ∈ A := by by_contra hn; exact ht (oppose.mpr hn)
        exact Or.inr ⟨mem_compl.mpr ht, hh⟩)
    rw [deg]

end PaletteRepair
end Stiebitz
