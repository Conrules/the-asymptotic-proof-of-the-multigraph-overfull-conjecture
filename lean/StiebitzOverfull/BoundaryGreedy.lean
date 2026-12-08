import StiebitzOverfull.BoundaryMatching

namespace Stiebitz

open Finset Function

variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]

/-- A colouring of some circuit classes extends by greedy insertion when
every remaining class has more available colours than conflicting classes. -/
theorem exists_greedy_extension (allowed : I → Finset C) (conflicts : I → I → Prop)
    [DecidableRel conflicts] (symm : ∀ ⦃i j⦄, conflicts i j → conflicts j i) (fixed add : Finset I) (c₀ : I → C)
    (hfixed : ∀ i ∈ fixed, c₀ i ∈ allowed i)
    (hproper : ∀ i ∈ fixed, ∀ j ∈ fixed, i ≠ j → conflicts i j → c₀ i ≠ c₀ j)
    (hroom : ∀ i ∈ add, (univ.filter (fun j => j ≠ i ∧ conflicts i j)).card < (allowed i).card) :
    ∃ c : I → C, (∀ i ∈ fixed, c i = c₀ i) ∧ (∀ i ∈ fixed ∪ add, c i ∈ allowed i) ∧
      ∀ i ∈ fixed ∪ add, ∀ j ∈ fixed ∪ add, i ≠ j → conflicts i j → c i ≠ c j := by
  classical
  induction add using Finset.induction_on with
  | empty => exact ⟨c₀, fun _ _ => rfl, by simpa using hfixed, by simpa using hproper⟩
  | @insert a B ha ih =>
    obtain ⟨c, hkeep, hc, hpc⟩ := ih (fun i hi => hroom i (mem_insert_of_mem hi))
    by_cases haf : a ∈ fixed
    · have heq : fixed ∪ insert a B = fixed ∪ B := by
        ext i; simp only [mem_union, mem_insert]; constructor <;> intro h
        · rcases h with h | rfl | h
          · exact Or.inl h
          · exact Or.inl haf
          · exact Or.inr h
        · tauto
      exact ⟨c, hkeep, heq ▸ hc, heq ▸ hpc⟩
    · let N := univ.filter (fun j => j ≠ a ∧ conflicts a j)
      let used := N.image c
      have hless : used.card < (allowed a).card := (card_image_le (f := c)).trans_lt
        (hroom a (mem_insert_self _ _))
      have hchoose : ¬ (allowed a ⊆ used) := fun h => (not_le_of_gt hless) (card_le_card h)
      obtain ⟨colour, hcolour, hfree⟩ := Finset.not_subset.mp hchoose
      let c' (i : I) := if i = a then colour else c i
      have hsame (i : I) (hi : i ≠ a) : c' i = c i := if_neg hi
      have hnbr (i : I) (hi : i ≠ a) (hconf : conflicts a i) : colour ≠ c i := by
        intro he
        apply hfree
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi, hconf⟩, he.symm⟩
      have hremove (i : I) (hi : i ∈ fixed ∪ insert a B) (hn : i ≠ a) : i ∈ fixed ∪ B := by
        simpa [hn] using hi
      refine ⟨c', fun i hi => (hsame i (fun h => haf (h ▸ hi))).trans (hkeep i hi), ?_, ?_⟩
      · intro i hi
        by_cases hia : i = a
        · subst i
          simpa [c'] using hcolour
        · rw [hsame i hia]
          exact hc i (hremove i hi hia)
      · intro i hi j hj hne hconf
        by_cases hia : i = a
        · subst i
          simpa [c', hne.symm] using hnbr j hne.symm hconf
        · by_cases hja : j = a
          · subst j
            exact ne_comm.mp (by simpa [c', hia] using hnbr i hia (symm hconf))
          · rw [hsame i hia, hsame j hja]
            exact hpc i (hremove i hi hia) j (hremove j hj hja) hne hconf

/-- A circuit whose real endpoint set has size at most `b` meets at most
`b d` other circuit endpoint sets. This implements the greedy insertion of
the remaining circuits, with the colours of earlier circuits held fixed. -/
theorem exists_greedy_endpoint_extension {V : Type} [DecidableEq V]
    (allowed : I → Finset C) (ends : I → Finset V) (fixed add : Finset I) (c₀ : I → C) (b d : ℕ)
    (hsize : ∀ i ∈ add, (ends i).card ≤ b) (hdeg : ∀ v, (univ.filter (fun i => v ∈ ends i)).card ≤ d)
    (hroom : ∀ i ∈ add, b * d < (allowed i).card)
    (hfixed : ∀ i ∈ fixed, c₀ i ∈ allowed i)
    (hproper : ∀ i ∈ fixed, ∀ j ∈ fixed, i ≠ j → c₀ i = c₀ j → Disjoint (ends i) (ends j)) :
    ∃ c : I → C, (∀ i ∈ fixed, c i = c₀ i) ∧ (∀ i ∈ fixed ∪ add, c i ∈ allowed i) ∧
      ∀ i ∈ fixed ∪ add, ∀ j ∈ fixed ∪ add, i ≠ j → c i = c j → Disjoint (ends i) (ends j) := by
  classical
  let R (i j : I) := ¬ Disjoint (ends i) (ends j)
  have hs : ∀ ⦃i j⦄, R i j → R j i := fun _ _ hab hn => hab hn.symm
  have hp (i : I) (hi : i ∈ fixed) (j : I) (hj : j ∈ fixed) (hne : i ≠ j) (hR : R i j) :
      c₀ i ≠ c₀ j := fun he => hR (hproper i hi j hj hne he)
  have h (i : I) (hi : i ∈ add) : (univ.filter (fun j => j ≠ i ∧ R i j)).card < (allowed i).card := by
    let S : Finset I := univ.filter (R i)
    have hsub : univ.filter (fun j => j ≠ i ∧ R i j) ⊆ S := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2⟩
    exact (card_le_card hsub).trans_lt
      ((conflict_count_le ends (ends i) d (fun v _ => hdeg v)).trans_lt
        ((Nat.mul_le_mul_right d (hsize i hi)).trans_lt (hroom i hi)))
  obtain ⟨c, hk, hc, hcol⟩ := exists_greedy_extension allowed R hs fixed add c₀ hfixed hp h
  exact ⟨c, hk, hc, fun i hi j hj hne he => not_not.mp (fun hn => hcol i hi j hj hne hn he)⟩

end Stiebitz
