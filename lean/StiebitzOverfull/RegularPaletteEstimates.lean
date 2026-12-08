import StiebitzOverfull.PaletteParity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! The per-colour omission bounds in both stages of the regular proof. -/

open Finset
open scoped BigOperators

namespace Stiebitz

/-- A bounded spread and an upper bound on the average bound every colour. -/
theorem colourCount_le_average_add {q : ℕ} (x : Fin q → ℝ) (M s : ℝ)
    (hmean : ∑ i, x i ≤ (q : ℝ) * M) (hspread : ∀ i j, x i ≤ x j + s) (i : Fin q) :
    x i ≤ M + s := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin q))) (fun j _ => hspread i j)
  simp only [sum_const, sum_add_distrib, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hmul : (q : ℝ) * x i ≤ (q : ℝ) * (M + s) := by linarith
  exact le_of_mul_le_mul_left hmul hq

namespace Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V]
  {G : Multigraph V E} {q : ℕ} {S : Finset E}

omit [Fintype V] in
def ColouringOn.edgeCount (C : G.ColouringOn S q) (i : Fin q) : ℕ :=
  (univ.filter fun e : ↥S => C.colour e = i).card

omit [Fintype V] in
def ColouringOn.coveredCount (C : G.ColouringOn S q) (i : Fin q) (A : Finset V) : ℕ :=
  (A.filter fun v => i ∈ C.coloursAt v).card

omit [Fintype V] [DecidableEq V] in
theorem ColouringOn.sum_edgeCount (C : G.ColouringOn S q) : (∑ i, C.edgeCount i) = S.card := by
  unfold ColouringOn.edgeCount
  have h := Finset.card_eq_sum_card_fiberwise (f := C.colour)
    (s := (univ : Finset ↥S)) (t := (univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ, Fintype.card_coe] using h.symm

theorem ColouringOn.coveredCount_univ (C : G.ColouringOn S q) (i : Fin q) :
    C.coveredCount i univ = 2 * C.edgeCount i := by
  unfold ColouringOn.coveredCount
  rw [C.card_covered]
  have hc : (C.colourGraph i).cutEdges univ = ∅ := by
    ext e
    simp only [(C.colourGraph i).mem_cutEdges, Finset.mem_univ, not_true_eq_false,
      and_false, false_and, or_self, Finset.notMem_empty]
  have hi : (C.colourGraph i).insideEdges univ = univ := by
    ext e
    simp only [(C.colourGraph i).mem_insideEdges, Finset.mem_univ, and_self]
  rw [hc, hi, Finset.card_empty, Nat.add_zero, Finset.card_univ, Fintype.card_coe]
  rfl

omit [Fintype V] in
theorem ColouringOn.coveredCount_add_compl (C : G.ColouringOn S q) (i : Fin q) (A : Finset V)
    [Fintype V] : C.coveredCount i A + C.coveredCount i Aᶜ = C.coveredCount i univ := by
  unfold ColouringOn.coveredCount
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_add_sum_compl]

omit [Fintype V] in
theorem ColouringOn.sum_coveredCount (C : G.ColouringOn S q) (A : Finset V) :
    (∑ i, C.coveredCount i A) = ∑ v ∈ A, (G.onEdges S).degree v := by
  unfold ColouringOn.coveredCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← C.card_coloursAt v, ← Finset.card_filter]
  simp

/-- If the balanced boundary has at most `q M` edges and its colour sizes
    differ by at most `s`, the number of vertices missing any colour from the
    *unused* palettes of a part is at most `2(M+s)`. -/
theorem ColouringOn.coveredCount_le_of_balanced_global (C : G.ColouringOn S q) (A : Finset V)
    {M s : ℝ} (hsize : (S.card : ℝ) ≤ q * M)
    (hspread : ∀ i j, (C.edgeCount i : ℝ) ≤ C.edgeCount j + s) (i : Fin q) :
    (C.coveredCount i A : ℝ) ≤ 2 * (M + s) := by
  have hsub : C.coveredCount i A ≤ C.coveredCount i univ :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
  have hmean : ∑ j, (C.edgeCount j : ℝ) ≤ (q : ℝ) * M := by
    rw [← Nat.cast_sum, C.sum_edgeCount]
    exact hsize
  have hi := colourCount_le_average_add (fun j => (C.edgeCount j : ℝ)) M s hmean hspread i
  rw [C.coveredCount_univ] at hsub
  have hsub' : (C.coveredCount i A : ℝ) ≤ 2 * C.edgeCount i := by exact_mod_cast hsub
  linarith

/-- The sharper bound in the last block: every colour covers each vertex outside
    the block, so the spread in that block is twice the global matching spread. -/
theorem ColouringOn.coveredCount_le_of_saturated_compl (C : G.ColouringOn S q) (A : Finset V)
    {M s : ℝ} (hdegree : ((∑ v ∈ A, (G.onEdges S).degree v : ℕ) : ℝ) ≤ (q : ℝ) * M)
    (hsat : ∀ i v, v ∉ A → i ∈ C.coloursAt v)
    (hspread : ∀ i j, (C.edgeCount i : ℝ) ≤ C.edgeCount j + s) (i : Fin q) :
    (C.coveredCount i A : ℝ) ≤ M + 2 * s := by
  have hf (j : Fin q) : C.coveredCount j Aᶜ = Aᶜ.card := by
    unfold ColouringOn.coveredCount
    rw [Finset.filter_eq_self.mpr (fun v hv => hsat j v (Finset.mem_compl.mp hv))]
  have hidentity (j : Fin q) : (C.coveredCount j A : ℝ) + (Aᶜ.card : ℝ) = 2 * C.edgeCount j := by
    have h := C.coveredCount_add_compl j A
    rw [hf, C.coveredCount_univ] at h
    exact_mod_cast h
  have hmean : ∑ j, (C.coveredCount j A : ℝ) ≤ q * M := by
    rw [← Nat.cast_sum, C.sum_coveredCount]
    exact hdegree
  have hs (a b : Fin q) : (C.coveredCount a A : ℝ) ≤ C.coveredCount b A + 2 * s := by
    linarith [hspread a b, hidentity a, hidentity b]
  exact colourCount_le_average_add (fun j => (C.coveredCount j A : ℝ)) M (2 * s) hmean hs i

end Multigraph

end Stiebitz
