import StiebitzOverfull.RegularizationParentForest

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} (G : Multigraph V E)

variable {G}

def ParentForest.parent (P : G.ParentForest) (v : Option V) : Option V :=
  v.elim none (fun w => (P.link w).map Prod.fst)

private theorem ParentForest.link_edge_injective (P : G.ParentForest)
    {v w a b : V} {e : E} (hv : P.link v = some (a, e)) (hw : P.link w = some (b, e)) : v = w := by
  have ha := P.link_endpoints hv
  have hb := P.link_endpoints hw
  unfold HasEndpoints at ha hb
  have hend : v = w ∨ (a = w ∧ b = v) := by
    rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hb with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact Or.inl (h₁.symm.trans h₃)
    · exact Or.inr ⟨h₂.symm.trans h₄, h₃.symm.trans h₁⟩
    · exact Or.inr ⟨h₁.symm.trans h₃, h₄.symm.trans h₂⟩
    · exact Or.inl (h₂.symm.trans h₄)
  rcases hend with h | ⟨haw, hbv⟩
  · exact h
  · have h₁ := P.rank_decreases v
    have h₂ := P.rank_decreases w
    rw [hv, Option.map_some] at h₁
    rw [hw, Option.map_some] at h₂
    rw [haw] at h₁
    rw [hbv] at h₂
    exact ((Nat.lt_asymm h₁) h₂).elim

variable [Fintype V] [DecidableEq V]

private theorem sum_old_parentDivergence (U : Finset V) (parent : Option V → Option V)
    (flow : Option V → ℤ) (hr : parent none = none) :
    ∑ v ∈ U, Stiebitz.parentDivergence univ parent flow (some v) =
      ∑ v : V, ((if v ∈ U then flow (some v) else 0) -
        (if parent (some v) ∈ U.map Function.Embedding.some then flow (some v) else 0)) := by
  have hsum := Stiebitz.sum_parentDivergence_univ (U.map Function.Embedding.some) parent flow
  rw [sum_map, Fintype.sum_option] at hsum
  simpa [hr] using hsum

variable [Fintype E] [DecidableEq E]

private theorem ParentForest.single_component_flux_bound (P : G.ParentForest) (U : Finset V)
    (flow : Option V → ℤ) (hflow : ∀ v, |flow v| ≤ 1) (r : V)
    (hU : ∀ v ∈ U, P.componentRoot v = r) :
    |∑ v ∈ U, Stiebitz.parentDivergence univ P.parent flow (some v)| ≤ (G.cutEdges U).card + 1 := by
  classical
  rw [sum_old_parentDivergence U P.parent flow rfl]
  let U' := U.map Function.Embedding.some
  let crosses (v : V) := (v ∈ U ∧ P.parent (some v) ∉ U') ∨ (v ∉ U ∧ P.parent (some v) ∈ U')
  let cross (v : V) := ((if v ∈ U then flow (some v) else 0) -
    (if P.parent (some v) ∈ U' then flow (some v) else 0))
  have habs (v : V) : |cross v| ≤ if crosses v then 1 else (0 : ℤ) := by
    by_cases h : v ∈ U <;> by_cases h' : P.parent (some v) ∈ U' <;>
      simp [cross, crosses, h, h', hflow]
  let X := univ.filter crosses
  have hXsum : (∑ v : V, if crosses v then (1 : ℤ) else 0) = (X.card : ℤ) := by
    rw [← sum_filter]
    simp [X]
  have hX : |∑ v : V, cross v| ≤ (X.card : ℤ) := by
    rw [← hXsum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => habs v)
  let R := X.filter (fun v => P.link v ≠ none)
  let A := X.filter (fun v => P.link v = none)
  let hit (v : V) := (P.link v).map Prod.snd
  have hRsub : R.image hit ⊆ (G.cutEdges U).map Function.Embedding.some := by
    intro oe hoe
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hoe
    obtain ⟨hx, hn⟩ := mem_filter.mp hv
    have hcross := (mem_filter.mp hx).2
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨w, e⟩ := p
    have he := P.link_endpoints hp
    have hx' : (v ∈ U ∧ w ∉ U) ∨ (v ∉ U ∧ w ∈ U) := by
      simpa [crosses, ParentForest.parent, U', hp] using hcross
    have hcut : e ∈ G.cutEdges U := by
      rw [G.mem_cutEdges]
      unfold HasEndpoints at he
      rcases he with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
      · rw [he₁, he₂]
        exact hx'
      · rw [he₁, he₂]
        tauto
    simpa [hit, hp] using hcut
  have hRinj : Set.InjOn hit (R : Set V) := by
    intro v hv w hw heq
    have hn₁ := (mem_filter.mp (show v ∈ R from hv)).2
    have hn₂ := (mem_filter.mp (show w ∈ R from hw)).2
    obtain ⟨⟨a, e⟩, ha⟩ := Option.ne_none_iff_exists'.mp hn₁
    obtain ⟨⟨b, f⟩, hb⟩ := Option.ne_none_iff_exists'.mp hn₂
    have hef : e = f := by simpa [hit, ha, hb] using heq
    subst f
    exact P.link_edge_injective ha hb
  have hRc : R.card ≤ (G.cutEdges U).card := by
    have hle := card_le_card hRsub
    rwa [card_image_of_injOn hRinj, card_map] at hle
  have hA : A ⊆ {r} := by
    intro v hv
    obtain ⟨hx, hnone⟩ := mem_filter.mp hv
    have hcross := (mem_filter.mp hx).2
    have hvU : v ∈ U := by simpa [crosses, ParentForest.parent, U', hnone] using hcross
    exact mem_singleton.mpr (((P.link_none_iff v).mp hnone).trans (hU v hvU))
  have hAc : A.card ≤ 1 := by simpa using card_le_card hA
  have hsplit : R.card + A.card = X.card := by
    simpa [R, A] using (card_filter_add_card_filter_not
      (s := X) (p := fun v => P.link v ≠ none))
  have hfinal : X.card ≤ (G.cutEdges U).card + 1 := by omega
  exact hX.trans (show (X.card : ℤ) ≤ ((G.cutEdges U).card : ℤ) + 1 by exact_mod_cast hfinal)

private theorem option_filter_card' {α : Type} [Fintype α] (p : Option α → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter (fun v : α => p (some v))).card + if p none then 1 else 0 := by
  simp only [card_filter, Fintype.sum_option]
  ac_rfl

/-- The forest supplies one signed extra slot at each vertex of odd
deficit. The two columns are globally balanced. Within a single component,
the discrepancy is at most its cut size plus the one possible auxiliary
root edge. -/
theorem ParentForest.exists_slotSigns (P : G.ParentForest) (f : V → ℕ) :
    ∃ z : V → ℤ, (∀ v, if Odd (f v) then |z v| = 1 else z v = 0) ∧
      |∑ v : V, z v| ≤ 1 ∧ ∀ U : Finset V, ∀ r : V, (∀ v ∈ U, P.componentRoot v = r) →
      |∑ v ∈ U, z v| ≤ (G.cutEdges U).card + 1 := by
  classical
  let B : Finset V := univ.filter (fun v => Odd (f v))
  let mark (v : Option V) :=
    v.elim (decide (Odd B.card)) (fun w => decide (Odd (f w)))
  have heven : Even ((univ : Finset (Option V)).filter (fun v => mark v)).card := by
    rw [option_filter_card']
    simp only [mark, Option.elim_none, Option.elim_some, decide_eq_true_eq]
    change Even (B.card + if Odd B.card then 1 else 0)
    by_cases h : Odd B.card
    · rw [if_pos h, Nat.even_iff, Nat.odd_iff] at *
      omega
    · simpa only [if_neg h, add_zero] using Nat.not_odd_iff_even.mp h
  have hdecrease (v : Option V) (_ : v ∈ univ) (hv : v ≠ none) :
      P.parent v ∈ univ ∧ P.rank (P.parent v) < P.rank v := by
    cases v with
    | none => exact (hv rfl).elim
    | some v => exact ⟨mem_univ _, P.rank_decreases v⟩
  obtain ⟨flow, _, hflow⟩ := Stiebitz.exists_parent_flow univ P.parent P.rank none (mem_univ _) rfl
    hdecrease mark heven
  let z (v : V) := Stiebitz.parentDivergence univ P.parent flow (some v)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro v
    simpa [mark, z] using (hflow (some v) (mem_univ _)).2
  · have hsum := Stiebitz.sum_parentDivergence_eq_zero P.parent flow
    rw [Fintype.sum_option] at hsum
    have heq : ∑ v : V, z v = - Stiebitz.parentDivergence univ P.parent flow none := by
      dsimp [z]
      omega
    rw [heq, abs_neg]
    have h := (hflow none (mem_univ _)).2
    by_cases hB : Odd B.card
    · have he : |Stiebitz.parentDivergence univ P.parent flow none| = 1 := by
        simpa [mark, hB] using h
      exact he.le
    · have he : Stiebitz.parentDivergence univ P.parent flow none = 0 := by
        simpa [mark, hB] using h
      simp [he]
  · intro U r hU
    exact P.single_component_flux_bound U flow (fun v => (hflow v (mem_univ _)).1) r hU

end Stiebitz.Multigraph
