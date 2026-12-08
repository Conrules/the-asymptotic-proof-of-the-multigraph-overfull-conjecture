import StiebitzOverfull.MatchingLaw
import StiebitzOverfull.EdmondsLimit
import StiebitzOverfull.RegularProof
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! Round fractional edge marginals down and colour the resulting copies. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.Multigraph

variable {V E : Type} (G : Multigraph V E)

/-- Replace each edge by the prescribed number of distinguishable copies. -/
def expandCopies (m : E → ℕ) : Multigraph V (Σ e, Fin (m e)) where
  tail a := G.tail a.1
  head a := G.head a.1
  loopless a := G.loopless a.1

variable [Fintype E] [DecidableEq V]

private theorem count_expanded_filter (m : E → ℕ) (P : E → Prop) [DecidablePred P] :
    (univ.filter (fun a : Σ e, Fin (m e) => P a.1)).card = ∑ e ∈ univ.filter P, m e := by
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : P e <;> simp [he]

theorem expandCopies_degree (m : E → ℕ) (v : V) :
    (G.expandCopies m).degree v = ∑ e ∈ G.incidentEdges v, m e := by
  unfold degree incidentEdges
  exact count_expanded_filter m (G.Incides v)

theorem expandCopies_inside_card (m : E → ℕ) (S : Finset V) :
    ((G.expandCopies m).insideEdges S).card = ∑ e ∈ G.insideEdges S, m e := by
  unfold insideEdges
  exact count_expanded_filter m (fun e => G.tail e ∈ S ∧ G.head e ∈ S)

/-- The weighted incidence identity works for arbitrary real edge weights. -/
theorem weighted_incidence_split [Fintype V] (x : E → ℝ) (S : Finset V) :
    (∑ v ∈ S, ∑ e ∈ G.incidentEdges v, x e) =
      2 * (∑ e ∈ G.insideEdges S, x e) + ∑ e ∈ G.cutEdges S, x e := by
  have h (v : V) (e : E) :
      (if G.Incides v e then x e else 0) =
      (if G.tail e = v then x e else 0) + (if G.head e = v then x e else 0) := by
    by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v
    · exact (G.loopless e (ht.trans hh.symm)).elim
    · simp [Incides, ht, hh]
    · simp [Incides, ht, hh]
    · simp [Incides, ht, hh]
  simp_rw [incidentEdges, Finset.sum_filter, h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
  rw [insideEdges, cutEdges, betweenEdges, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;> simp [ht, hh, two_mul]

/-- After scaling by an integer, rounding down each edge weight incurs at most
    one unit of loss per original edge copy. -/
noncomputable def roundedCopies (x : E → ℝ) (k : ℕ) (e : E) : ℕ := ⌊(k : ℝ) * x e⌋₊

omit [Fintype E] in
private theorem rounded_sum_bounds (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (k : ℕ) (A : Finset E) :
    ((∑ e ∈ A, roundedCopies x k e : ℕ) : ℝ) ≤ (k : ℝ) * ∑ e ∈ A, x e ∧
    (k : ℝ) * (∑ e ∈ A, x e) ≤ ((∑ e ∈ A, roundedCopies x k e : ℕ) : ℝ) + A.card := by
  rw [Nat.cast_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun e _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hx e))
  · calc
      _ ≤ ∑ e ∈ A, ((roundedCopies x k e : ℝ) + 1) :=
        Finset.sum_le_sum fun e _ => (Nat.lt_floor_add_one _).le
      _ = _ := by simp [Finset.sum_add_distrib]

section ScaledColourings

variable [Fintype V]

/-- Odd-cut inequalities and unit incidence sums guarantee capacity after rounding.
    The rounded graph need only have maximum degree at most the scale. -/
theorem rounded_feasible (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hvertices : ∀ v, ∑ e ∈ G.incidentEdges v, x e = 1)
    (hcuts : ∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.cutEdges S, x e) (k : ℕ) :
    (G.expandCopies (roundedCopies x k)).maxDegree ≤ k ∧
    (G.expandCopies (roundedCopies x k)).OddCapacity k ∧
    ∀ v, k ≤ (G.expandCopies (roundedCopies x k)).degree v + G.degree v := by
  constructor
  · apply (Multigraph.maxDegree_le_iff _ _).mpr
    intro v
    have h := (rounded_sum_bounds x hx k (G.incidentEdges v)).1
    rw [hvertices v, mul_one, ← G.expandCopies_degree] at h
    exact_mod_cast h
  constructor
  · intro S hS
    have hw := G.weighted_incidence_split x S
    simp_rw [hvertices] at hw
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hw
    have hc := hcuts S hS
    have hcap : 2 * (∑ e ∈ G.insideEdges S, x e) ≤ (S.card : ℝ) - 1 := by linarith
    have hb := (rounded_sum_bounds x hx k (G.insideEdges S)).1
    rw [← G.expandCopies_inside_card] at hb
    have hh := mul_le_mul_of_nonneg_left hcap (show (0 : ℝ) ≤ k from Nat.cast_nonneg _)
    have hs : 1 ≤ S.card := by obtain ⟨j, hj⟩ := hS; omega
    have ht : (2 : ℝ) * (((G.expandCopies (roundedCopies x k)).insideEdges S).card : ℝ) ≤
        (k : ℝ) * (S.card - 1) := by nlinarith only [hh, hb]
    exact_mod_cast ht
  · intro v
    have h := (rounded_sum_bounds x hx k (G.incidentEdges v)).2
    rw [hvertices v, mul_one, ← G.expandCopies_degree] at h
    exact_mod_cast h

end ScaledColourings

section ProjectedColours

variable [DecidableEq E] {m : E → ℕ} {q : ℕ}

/-- The original edges appearing in a colour class of the expanded graph. -/
def projectedColour (C : (Σ e, Fin (m e)) → Fin q) (i : Fin q) : Finset E :=
  (univ.filter (fun a => C a = i)).image Sigma.fst

theorem mem_projectedColour {C : (Σ e, Fin (m e)) → Fin q} {i : Fin q} {e : E} :
    e ∈ projectedColour C i ↔ ∃ j : Fin (m e), C ⟨e, j⟩ = i := by
  unfold projectedColour
  constructor
  · intro h
    obtain ⟨⟨f, j⟩, hj, hfe⟩ := Finset.mem_image.mp h
    change f = e at hfe
    subst f
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨⟨e, j⟩, Finset.mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- The proper colour labels on the copies of a particular edge are injective. -/
theorem injective_on_bundle {C : (Σ e, Fin (m e)) → Fin q}
    (hC : (G.expandCopies m).ProperColoring C) (e : E) :
    Function.Injective (fun j : Fin (m e) => C ⟨e, j⟩) := by
  intro j l h
  by_contra hn
  apply hC ?_ ⟨G.tail e, Or.inl rfl, Or.inl rfl⟩ h
  intro he
  exact hn (by simpa using he)

omit [DecidableEq V] in
theorem card_projectedColour_occurrences {C : (Σ e, Fin (m e)) → Fin q}
    (hC : (G.expandCopies m).ProperColoring C) (e : E) :
    (univ.filter (fun i => e ∈ projectedColour C i)).card = m e := by
  have hEq : univ.filter (fun i => e ∈ projectedColour C i) =
      (univ : Finset (Fin (m e))).image (fun j => C ⟨e, j⟩) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_projectedColour]
  rw [hEq, Finset.card_image_of_injective _ (G.injective_on_bundle hC e), Finset.card_univ, Fintype.card_fin]

theorem projectedColour_incident_le_one {C : (Σ e, Fin (m e)) → Fin q}
    (hC : (G.expandCopies m).ProperColoring C) (i : Fin q) (v : V) :
    (projectedColour C i ∩ G.incidentEdges v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  rw [Finset.mem_inter, mem_projectedColour, G.mem_incidentEdges] at he hf
  obtain ⟨⟨j, hj⟩, hev⟩ := he
  obtain ⟨⟨l, hl⟩, hfv⟩ := hf
  by_contra hne
  exact hC (e := ⟨e, j⟩) (f := ⟨f, l⟩)
    (fun heq => hne (congrArg Sigma.fst heq)) ⟨v, hev, hfv⟩ (hj.trans hl.symm)

noncomputable def missingColours (G : Multigraph V E) (m : E → ℕ)
    (C : (Σ e, Fin (m e)) → Fin q) (v : V) : Finset (Fin q) :=
  (((G.expandCopies m).incidentEdges v).image C)ᶜ

omit [DecidableEq E] in
theorem card_missingColours {C : (Σ e, Fin (m e)) → Fin q}
    (hC : (G.expandCopies m).ProperColoring C) (v : V) :
    (G.missingColours m C v).card = q - (G.expandCopies m).degree v := by
  have hinj : Set.InjOn C ((G.expandCopies m).incidentEdges v : Set (Σ e, Fin (m e))) := by
    intro a ha b hb h
    by_contra hn
    exact hC hn ⟨v, (G.expandCopies m).mem_incidentEdges.mp ha,
      (G.expandCopies m).mem_incidentEdges.mp hb⟩ h
  rw [missingColours, Finset.card_compl, Finset.card_image_of_injOn hinj, Fintype.card_fin, degree]

omit [DecidableEq E] in
theorem covered_of_not_missing {C : (Σ e, Fin (m e)) → Fin q} {i : Fin q} {v : V}
    (hi : i ∉ G.missingColours m C v) :
    ∃ a : Σ e, Fin (m e), G.Incides v a.1 ∧ C a = i := by
  have h : i ∈ ((G.expandCopies m).incidentEdges v).image C := by simpa [missingColours] using hi
  obtain ⟨a, ha, hC⟩ := Finset.mem_image.mp h
  exact ⟨a, (G.expandCopies m).mem_incidentEdges.mp ha, hC⟩

variable [Fintype V]

/-- Only a constant number of colours fail to cover every vertex. Each vertex
    loses at most one slot per original incident edge, plus the extra colour. -/
theorem card_imperfect_colours {k : ℕ} {C : (Σ e, Fin (m e)) → Fin (k + 1)}
    (hC : (G.expandCopies m).ProperColoring C)
    (hloss : ∀ v, k ≤ (G.expandCopies m).degree v + G.degree v) :
    (univ.filter (fun i => ¬ G.PerfectMatching (projectedColour C i))).card ≤
      Fintype.card V * (Fintype.card E + 1) := by
  let missing := fun v => G.missingColours m C v
  have hmissing (v : V) : (missing v).card ≤ Fintype.card E + 1 := by
    have h₀ := G.card_missingColours hC v
    have h₁ : G.degree v ≤ Fintype.card E := Finset.card_le_univ _
    have h₂ := hloss v
    change (G.missingColours m C v).card ≤ _
    rw [h₀]
    exact Nat.sub_le_iff_le_add.mpr (by omega)
  have hsubset : univ.filter (fun i => ¬G.PerfectMatching (projectedColour C i)) ⊆ univ.biUnion missing := by
    intro i hi
    by_contra hout
    have hn := (Finset.mem_filter.mp hi).2
    apply hn
    intro v
    have hnot : i ∉ missing v := fun hv => hout (Finset.mem_biUnion.mpr ⟨v, mem_univ _, hv⟩)
    obtain ⟨a, ha, hcolour⟩ := G.covered_of_not_missing hnot
    have hmem : a.1 ∈ projectedColour C i ∩ G.incidentEdges v := Finset.mem_inter.mpr
      ⟨mem_projectedColour.mpr ⟨a.2, hcolour⟩, G.mem_incidentEdges.mpr ha⟩
    have h₁ := Finset.card_pos.mpr ⟨_, hmem⟩
    have h₂ := G.projectedColour_incident_le_one hC i v
    exact le_antisymm h₂ h₁
  calc
    _ ≤ (univ.biUnion missing).card := Finset.card_le_card hsubset
    _ ≤ ∑ v : V, (missing v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v : V, (Fintype.card E + 1) := Finset.sum_le_sum fun v _ => hmissing v
    _ = _ := by simp

set_option maxHeartbeats 800000 in
/-- Construct the empirical matchings used to extract a convex decomposition
    from Goldberg–Seymour, for every integer scale. -/
theorem exists_floor_colour_classes (hgold : GoldbergSeymourBound) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hvertices : ∀ v, ∑ e ∈ G.incidentEdges v, x e = 1)
    (hcuts : ∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.cutEdges S, x e) (k : ℕ) :
    ∃ M : Fin (k + 1) → Finset E,
      (univ.filter (fun i => ¬G.PerfectMatching (M i))).card ≤ Fintype.card V * (Fintype.card E + 1) ∧
        ∀ e, (univ.filter (fun i => e ∈ M i)).card = ⌊(k : ℝ) * x e⌋₊ := by
  obtain ⟨hd, ho, hl⟩ := G.rounded_feasible x hx hvertices hcuts k
  obtain ⟨C, hC⟩ := hgold (G.expandCopies (roundedCopies x k)) k hd ho
  exact ⟨projectedColour C, G.card_imperfect_colours hC hl, G.card_projectedColour_occurrences hC⟩

/-- The perfect-matching polytope inequalities are sufficient by edge-colouring
    rounded copies and taking a limit of empirical perfect-matching laws. -/
theorem matchingLaw_of_goldbergSeymour (hgold : GoldbergSeymourBound) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (hvertices : ∀ v, ∑ e ∈ G.incidentEdges v, x e = 1)
    (hcuts : ∀ S : Finset V, Odd S.card → 1 ≤ ∑ e ∈ G.cutEdges S, x e) :
    G.MatchingLaw x :=
  G.matchingLaw_of_floor_classes x hx (Fintype.card V * (Fintype.card E + 1))
    (G.exists_floor_colour_classes hgold x hx hvertices hcuts)

end ProjectedColours

end Stiebitz.Multigraph
