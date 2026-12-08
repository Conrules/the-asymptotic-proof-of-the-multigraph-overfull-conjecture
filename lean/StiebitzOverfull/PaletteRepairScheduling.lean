import StiebitzOverfull.PalettePathCounting
import StiebitzOverfull.AxiomAudit

/-! Greedy scheduling of the manuscript's alternating repair paths. The used
bundles and the loads at internal vertices are shared by all requests. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.PaletteRepair

variable {V I J : Type} {Choice : J → Type}

noncomputable def internalVisits (inside : ∀ j, Choice j → Finset V)
    (S : Finset J) (choosePath : ∀ j, Choice j) (v : V) : ℕ :=
  ∑ j ∈ S, if v ∈ inside j (choosePath j) then 1 else 0

noncomputable def usedBundles (bundle : ∀ j, Choice j → Finset I)
    (S : Finset J) (choosePath : ∀ j, Choice j) : Finset I :=
  S.biUnion fun j => bundle j (choosePath j)

variable [Fintype V] [Fintype J]

omit [Fintype J] in
theorem sum_internalVisits (inside : ∀ j, Choice j → Finset V)
    (S : Finset J) (choosePath : ∀ j, Choice j) :
    (∑ v, internalVisits inside S choosePath v) = ∑ j ∈ S, (inside j (choosePath j)).card := by
  unfold internalVisits
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_filter]
  simp

omit [Fintype V] [Fintype J] in
theorem card_usedBundles (bundle : ∀ j, Choice j → Finset I)
    (S : Finset J) (choosePath : ∀ j, Choice j) :
    (usedBundles bundle S choosePath).card ≤ ∑ j ∈ S, (bundle j (choosePath j)).card :=
  Finset.card_biUnion_le

omit [Fintype V] in
theorem card_incident_usedBundles
    (inside : ∀ j, Choice j → Finset V) (bundle : ∀ j, Choice j → Finset I)
    (incident : V → Finset I) (ends : J → V → ℕ) (F : ∀ j, Finset (Choice j))
    (hlocal : ∀ j p, p ∈ F j → ∀ v,
      (bundle j p ∩ incident v).card ≤ (if v ∈ inside j p then 2 else 0) + ends j v)
    (S : Finset J) (choosePath : ∀ j, Choice j) (hfit : ∀ j ∈ S, choosePath j ∈ F j)
    (v : V) :
    (usedBundles bundle S choosePath ∩ incident v).card ≤
      2 * internalVisits inside S choosePath v + ∑ j, ends j v := by
  have hsub : usedBundles bundle S choosePath ∩ incident v ⊆
      S.biUnion (fun j => bundle j (choosePath j) ∩ incident v) := by
    intro e he
    obtain ⟨j, hj, hpath⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp he).1
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hpath, (Finset.mem_inter.mp he).2⟩⟩
  have hend : (∑ j ∈ S, ends j v) ≤ ∑ j, ends j v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have hmul :
      (∑ j ∈ S, if v ∈ inside j (choosePath j) then 2 else 0) =
      2 * internalVisits inside S choosePath v := by
    unfold internalVisits
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split <;> simp_all
  calc
    _ ≤ (S.biUnion (fun j => bundle j (choosePath j) ∩ incident v)).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ S, (bundle j (choosePath j) ∩ incident v).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ S, ((if v ∈ inside j (choosePath j) then 2 else 0) + ends j v) :=
      Finset.sum_le_sum (fun j hj => hlocal j _ (hfit j hj) v)
    _ ≤ _ := by rw [Finset.sum_add_distrib, hmul]; exact Nat.add_le_add_left hend _

/-- Given the counting bound for rejecting paths, all requests can be met with
one global set of used bundles and one global internal-load cap. The endpoint
budget counts the two endpoints separately, including in a closed walk. -/
theorem schedule_palette_repairs
    (inside : ∀ j, Choice j → Finset V) (bundle : ∀ j, Choice j → Finset I)
    (incident : V → Finset I) (ends : J → V → ℕ) (F : ∀ j, Finset (Choice j))
    (L T B : ℕ)
    (hinside : ∀ j p, p ∈ F j → (inside j p).card ≤ L)
    (hlocal : ∀ j p, p ∈ F j → ∀ v,
      (bundle j p ∩ incident v).card ≤ (if v ∈ inside j p then 2 else 0) + ends j v)
    (hends : ∀ v, (∑ j, ends j v) ≤ B)
    (hpick : ∀ (j : J) (high : Finset V) (already : Finset I),
      T * high.card ≤ L * Fintype.card J →
      (∀ v, (already ∩ incident v).card ≤ 2 * T + B) →
      ∃ p ∈ F j, Disjoint (inside j p) high ∧ Disjoint (bundle j p) already) :
    ∃ choosePath : ∀ j, Choice j,
      (∀ j, choosePath j ∈ F j) ∧
      (∀ i j, i ≠ j → Disjoint (bundle i (choosePath i)) (bundle j (choosePath j))) ∧
      (∀ v, internalVisits inside univ choosePath v ≤ T) ∧
      (∀ v, (usedBundles bundle univ choosePath ∩ incident v).card ≤ 2 * T + B) := by
  classical
  let visits := internalVisits inside
  let used := usedBundles bundle
  have hpartial (S : Finset J) : ∃ f : ∀ j, Choice j,
      (∀ j ∈ S, f j ∈ F j) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (bundle i (f i)) (bundle j (f j))) ∧
      ∀ v, visits S f v ≤ T := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 (j : J) : ∃ p, p ∈ F j :=
        let ⟨p, hp, _⟩ := hpick j ∅ ∅ (by simp) (by simp)
        ⟨p, hp⟩
      choose f hf using h0
      exact ⟨f, by simp, by simp, by simp [visits, internalVisits]⟩
    | insert i S hi inductionS =>
      obtain ⟨f, hfit, hdisjoint, hvisit⟩ := inductionS
      let high : Finset V := univ.filter fun v => T ≤ visits S f v
      have hmass : (∑ v, visits S f v) ≤ L * Fintype.card J := by
        rw [show visits = internalVisits inside from rfl, sum_internalVisits]
        calc
          _ ≤ ∑ _j ∈ S, L := Finset.sum_le_sum (fun j hj => hinside j _ (hfit j hj))
          _ = L * S.card := by simp [mul_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_univ S)
      have hhigh : T * high.card ≤ L * Fintype.card J := by
        calc
          _ = ∑ _v ∈ high, T := by simp [mul_comm]
          _ ≤ ∑ v ∈ high, visits S f v :=
            Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
          _ ≤ ∑ v, visits S f v :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ high)
          _ ≤ _ := hmass
      have hcap (v : V) : (used S f ∩ incident v).card ≤ 2 * T + B :=
        (card_incident_usedBundles inside bundle incident ends F hlocal S f hfit v).trans
          (Nat.add_le_add (Nat.mul_le_mul_left 2 (hvisit v)) (hends v))
      obtain ⟨p, hp, hvdisj, hpdisj⟩ := hpick i high (used S f) hhigh hcap
      let g (j : J) : Choice j := if h : j = i then h.symm ▸ p else f j
      have hgi : g i = p := by simp [g]
      have hgS (j : J) (hj : j ∈ S) : g j = f j := by
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        simp [g,hne]
      refine ⟨g, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [hgi]
        · rw [hgS j hj]
          exact hfit j hj
      · intro a ha b hb hab
        have hnew (j : J) (hj : j ∈ S) :
            Disjoint (bundle i p) (bundle j (f j)) :=
          hpdisj.mono_right (fun e he => Finset.mem_biUnion.mpr ⟨j, hj, he⟩)
        rcases Finset.mem_insert.mp ha with rfl | haS
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · exact (hab rfl).elim
          · rw [hgi, hgS b hbS]
            exact hnew b hbS
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · rw [hgS a haS, hgi]
            exact (hnew a haS).symm
          · rw [hgS a haS, hgS b hbS]
            exact hdisjoint a haS b hbS hab
      · intro v
        have hsum : visits (insert i S) g v =
            (if v ∈ inside i p then 1 else 0) + visits S f v := by
          unfold visits internalVisits
          rw [Finset.sum_insert hi, hgi]
          congr 1
          exact Finset.sum_congr rfl (fun j hj => by rw [hgS j hj])
        rw [hsum]
        by_cases hv : v ∈ inside i p
        · have hn : v ∉ high := fun hh => Finset.disjoint_left.mp hvdisj hv hh
          have hl : visits S f v < T := by simpa [high, Nat.not_le] using hn
          simp only [hv, if_true]
          omega
        · simpa only [hv, if_false, zero_add] using hvisit v
  obtain ⟨f, hfit, hdisjoint, hvisit⟩ := hpartial (univ : Finset J)
  refine ⟨f, fun j => hfit j (Finset.mem_univ _),
    fun i j h => hdisjoint i (Finset.mem_univ _) j (Finset.mem_univ _) h, hvisit, fun v => ?_⟩
  exact (card_incident_usedBundles inside bundle incident ends F hlocal univ f hfit v).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 2 (hvisit v)) (hends v))

#audit_mathlib_axioms schedule_palette_repairs

end Stiebitz.PaletteRepair
