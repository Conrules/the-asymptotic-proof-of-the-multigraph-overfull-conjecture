import StiebitzOverfull.Counting
import Mathlib.Tactic

/-! A proper colouring descends through the tight odd blocks of an expansion. -/

open Finset
open scoped BigOperators

namespace Stiebitz.Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Multigraph V E}

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem matching_of_monochromatic {q : ℕ} {c : E → Fin q}
    (hc : G.ProperColoring c) {M : Finset E} {i : Fin q}
    (hM : ∀ e ∈ M, c e = i) : G.EdgeMatching M := by
  intro e f he hf hne hadj
  exact hc hne hadj ((hM e he).trans (hM f hf).symm)

omit [Fintype V] in
/-- Saturation of every colour class on a tight odd vertex set. -/
theorem color_inside_of_tight_odd {q : ℕ} {c : E → Fin q}
    (hc : G.ProperColoring c) {S : Finset V} {m : ℕ}
    (hodd : S.card = 2 * m + 1) (htight : (G.insideEdges S).card = q * m)
    (i : Fin q) : ((G.insideEdges S).filter (fun e => c e = i)).card = m := by
  let A := fun j : Fin q => (G.insideEdges S).filter (fun e => c e = j)
  have hle (j : Fin q) : (A j).card ≤ m := by
    have hm : G.EdgeMatching (A j) :=
      matching_of_monochromatic hc (fun _ h => (Finset.mem_filter.mp h).2)
    have hcard := hm.two_card_le_of_inside G (Finset.filter_subset _ _)
    omega
  have hsum : ∑ j : Fin q, (A j).card = q * m := by
    rw [← htight]
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  by_contra! hne
  have hi : (A i).card < m := lt_of_le_of_ne (hle i) hne
  have hlt : (∑ j : Fin q, (A j).card) < ∑ _j : Fin q, m :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩
  simp [hsum] at hlt

/-- A colour can meet a tight odd block in at most one edge leaving that block. -/
theorem ProperColoring.across_tight_odd {q : ℕ} {c : E → Fin q}
    (hc : G.ProperColoring c) (S : Finset V) (hodd : Odd S.card)
    (htight : 2 * (G.insideEdges S).card = q * (S.card - 1))
    {e f : E} (hef : e ≠ f) (he : e ∈ G.cutEdges S) (hf : f ∈ G.cutEdges S) :
    c e ≠ c f := by
  classical
  intro hcf
  obtain ⟨m, hm⟩ := hodd
  have hm' : S.card = 2 * m + 1 := by omega
  have hh : (G.insideEdges S).card = q * m := by
    rw [show S.card - 1 = 2 * m by omega, ← Nat.mul_assoc, Nat.mul_comm q 2,
      Nat.mul_assoc] at htight
    omega
  let A := (G.insideEdges S).filter (fun d => c d = c e)
  have hA : A.card = m := color_inside_of_tight_odd hc hm' hh (c e)
  have ext (d : E) (hd : d ∈ G.cutEdges S) :
      ∃ v, d ∈ G.insideEdges (insert v S) ∧ d ∉ G.insideEdges S := by
    rcases G.mem_cutEdges.mp hd with h | h
    · exact ⟨G.head d, G.mem_insideEdges.mpr ⟨Finset.mem_insert_of_mem h.1,
        Finset.mem_insert_self ..⟩, fun hd => h.2 ((G.mem_insideEdges.mp hd).2)⟩
    · exact ⟨G.tail d, G.mem_insideEdges.mpr ⟨Finset.mem_insert_self ..,
        Finset.mem_insert_of_mem h.2⟩, fun hd => h.1 ((G.mem_insideEdges.mp hd).1)⟩
  obtain ⟨u, hlu, hnu⟩ := ext e he
  obtain ⟨v, hlv, hnv⟩ := ext f hf
  let T := insert u (insert v S)
  let M := insert e (insert f A)
  have hnotE : e ∉ insert f A := by
    simp only [Finset.mem_insert, hef, false_or]
    exact fun h => hnu (Finset.mem_filter.mp h).1
  have hnotF : f ∉ A := fun h => hnv (Finset.mem_filter.mp h).1
  have hmc : M.card = m + 2 := by
    simp [M, Finset.card_insert_of_notMem hnotE, Finset.card_insert_of_notMem hnotF, hA]
  have hmatch : G.EdgeMatching M := by
    apply matching_of_monochromatic hc
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · rfl
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hcf.symm
    · exact (Finset.mem_filter.mp hd).2
  have hsub : M ⊆ G.insideEdges T := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · have hin : insert u S ⊆ T := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hin
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hin)
      exact G.insideEdges_mono hin hlu
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact G.insideEdges_mono (Finset.subset_insert ..) hlv
    · exact G.insideEdges_mono ((Finset.subset_insert ..).trans (Finset.subset_insert ..))
        (Finset.mem_filter.mp hd).1
  have hsize := hmatch.two_card_le_of_inside G hsub
  have ht : T.card ≤ S.card + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  omega

variable {W F : Type} [Fintype W] [DecidableEq W] [Fintype F]
  (H : Multigraph W F) (π : W → V)

omit [Fintype V] [Fintype E] in
/-- Cross-block edge copies are injected into the expansion with their endpoints over the
    corresponding original vertices. If the fibers of the expansion map are tight odd sets,
    a colouring of the expansion descends to the original graph. -/
theorem edgeColorable_of_tight_projection {q : ℕ} (ι : E ↪ F)
    (ht : ∀ e, π (H.tail (ι e)) = G.tail e)
    (hh : ∀ e, π (H.head (ι e)) = G.head e)
    (hodd : ∀ v, Odd (univ.filter (fun w => π w = v)).card)
    (htight : ∀ v, let S := univ.filter (fun w => π w = v)
      2 * (H.insideEdges S).card = q * (S.card - 1))
    (hc : H.EdgeColorable q) : G.EdgeColorable q := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨c ∘ ι, ?_⟩
  intro e f hef hadj
  obtain ⟨v, hev, hfv⟩ := hadj
  let S := univ.filter (fun w => π w = v)
  have hcross (d : E) (hd : G.Incides v d) : ι d ∈ H.cutEdges S := by
    rw [H.mem_cutEdges]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ht d, hh d]
    rcases hd with hd | hd
    · exact Or.inl ⟨hd, fun hh' => G.loopless d (hd.trans hh'.symm)⟩
    · exact Or.inr ⟨fun ht' => G.loopless d (ht'.trans hd.symm), hd⟩
  exact hc.across_tight_odd S (hodd v) (htight v) (ι.injective.ne hef)
    (hcross e hev) (hcross f hfv)

end Stiebitz.Multigraph

