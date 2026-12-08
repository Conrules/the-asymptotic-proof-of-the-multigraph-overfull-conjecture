import StiebitzOverfull.RegularSeedPalette
import StiebitzOverfull.RegularGreedy

/-! Greedy insertion of the same-side copies in the final bipartite seed. -/

namespace Stiebitz

open Finset

namespace CoverCell

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The bipartite block is an exact inclusion of the crossing copies. -/
def bipartiteExactInclusion (C : Finset (DoubleVertex V)) (R : Multigraph V E)
    (hd : Disjoint (side C false) (side C true)) :
    (bipartiteBlock C R).ExactInclusion R (R.betweenEdges (side C false) (side C true)) where
  vertex := ⟨bipartiteValue C, bipartiteValue_injective C hd⟩
  edge := Equiv.refl _
  tail_eq e := (bipartiteBlock_tail_value C R e).symm
  head_eq e := (bipartiteBlock_head_value C R e).symm

end CoverCell

namespace ReserveApplication

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R : Multigraph V E} {q μ : ℕ}
variable {α boundaryMin : ℝ} {η : ℝ → ℕ → ℝ} {M : ℝ → ℕ → ℕ}
variable {P : RegularPartitionSchedule α boundaryMin η M} (A : ReserveApplication P R q μ)

/-- Keep the actual exterior colouring and add all same-side copies in the
bipartite seed. The only missing edges are the crossing block copies. -/
theorem bipartite_seed_add_within (hreg : R.Regular q) (hμ : 0 < μ) (hq : 0 < q)
    (hfix : CoverCell.flipped (A.partition.cellFor A.seed) ≠ A.partition.cellFor A.seed)
    (C : R.ColouringOn (R.insideEdges A.seed)ᶜ q) :
    Nonempty (R.ColouringOn (R.betweenEdges (CoverCell.side (A.partition.cellFor A.seed) false)
      (CoverCell.side (A.partition.cellFor A.seed) true))ᶜ q) := by
  let cell := A.partition.cellFor A.seed
  let X := R.betweenEdges (CoverCell.side cell false) (CoverCell.side cell true)
  let Y := R.insideEdges A.seed \ X
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsmall := A.partition.loss_small.trans (mul_le_mul_of_nonneg_right
    (regularFirstError_le α P.ζ₁ η A.b A.L).1 (Nat.cast_nonneg R.order : (0 : ℝ) ≤ R.order))
  have hscaled := mul_le_mul_of_nonneg_left A.size_upper (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
  have hloss : A.partition.loss ≤ 6 / 1000 * ((q : ℝ) / μ) := by
    linarith only [hsmall, hscaled]
  have hscaled' := mul_le_mul_of_nonneg_right hloss (show (0 : ℝ) ≤ μ from hμ'.le)
  rw [mul_assoc, div_mul_cancel₀ _ hμ'.ne'] at hscaled'
  have hroom : 2 * (μ : ℝ) * A.partition.loss < q := by nlinarith only [hscaled', hq']
  have hproj : CoverCell.project cell = A.seed := A.partition.projection A.seed A.seed_mem
  have hX : X ⊆ R.insideEdges A.seed := by
    intro e he
    have hs (v : V) (tag : Bool) (hv : v ∈ CoverCell.side cell tag) : v ∈ A.seed := by
      rw [← hproj]
      exact Finset.mem_image.mpr ⟨(tag, v), CoverCell.mem_side.mp hv, rfl⟩
    rcases R.mem_betweenEdges.mp he with h | h
    · exact R.mem_insideEdges.mpr ⟨hs _ false h.1, hs _ true h.2⟩
    · exact R.mem_insideEdges.mpr ⟨hs _ true h.1, hs _ false h.2⟩
  have hYX : (R.insideEdges A.seed)ᶜ ∪ Y = Xᶜ := by
    ext e
    simp only [Y, mem_union, mem_compl, mem_sdiff]
    exact ⟨fun h hx => h.elim (fun hi => hi (hX hx)) (fun h => h.2 hx),
      fun hx => (em (e ∈ R.insideEdges A.seed)).elim (fun hi => Or.inr ⟨hi, hx⟩) Or.inl⟩
  have hd := A.partition.bipartite_disjoint A.seed A.seed_mem hfix
  let I := CoverCell.bipartiteExactInclusion cell R hd
  have hdeg (v : V) (hv : v ∈ A.seed) : ((R.onEdges Xᶜ).degree v : ℝ) ≤ μ * A.partition.loss := by
    have hv' : v ∈ CoverCell.side cell false ∨ v ∈ CoverCell.side cell true := by
      rw [← mem_union, ← CoverCell.project_eq_union_sides, hproj]
      exact hv
    let w := CoverCell.bipartiteVertex cell v hv'
    have hw : I.vertex w = v := CoverCell.bipartiteValue_vertex cell v hv'
    have hbd := A.partition.bipartite_degree A.seed A.seed_mem hfix w
    rw [I.degree_eq w, hw] at hbd
    have hsum : (R.onEdges X).degree v + (R.onEdges Xᶜ).degree v = q := by
      rw [R.onEdges_degree, R.onEdges_degree,
        show R.incidentEdges v ∩ Xᶜ = R.incidentEdges v \ X by ext e; simp,
        add_comm, card_sdiff_add_card_inter]
      exact hreg v
    have hsum' : ((R.onEdges X).degree v : ℝ) + (R.onEdges Xᶜ).degree v = q := by exact_mod_cast hsum
    linarith only [hbd, hsum']
  obtain ⟨D, _⟩ := C.greedy_insert Y hq (by
    intro e he
    rw [hYX]
    obtain ⟨ht, hh⟩ := R.mem_insideEdges.mp (mem_sdiff.mp he).1
    exact_mod_cast (show ((R.onEdges Xᶜ).degree (R.tail e) : ℝ) +
      (R.onEdges Xᶜ).degree (R.head e) < q by linarith only [hdeg _ ht, hdeg _ hh, hroom]))
  exact ⟨hYX ▸ D⟩

end ReserveApplication

end Stiebitz
