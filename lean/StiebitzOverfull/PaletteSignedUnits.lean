import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

/-! Pairing the signed deficit units in the palette repair argument. -/

open Finset
open scoped BigOperators

namespace Stiebitz.PaletteRepair

/-- One unit per unit of absolute deficit, with its original vertex retained. -/
abbrev Units {V : Type} (a : V → ℤ) := Σ v : V, Fin (a v).natAbs

def Positive {V : Type} (a : V → ℤ) (u : Units a) : Prop := 0 < a u.1

instance {V : Type} (a : V → ℤ) (u : Units a) : Decidable (Positive a u) :=
  inferInstanceAs (Decidable (0 < a u.1))

theorem unit_nonzero {V : Type} {a : V → ℤ} (u : Units a) : a u.1 ≠ 0 := by
  intro h
  have h' := u.2.isLt
  have h0 : (a u.1).natAbs = 0 := by simp [h]
  have : u.2.val < 0 := h0 ▸ h'
  omega

/-- A two-element partition, represented by its fixed-point-free partner involution. -/
structure Pairing (U : Type) where
  partner : U → U
  involutive : Function.Involutive partner
  ne : ∀ u, partner u ≠ u

namespace Pairing

noncomputable def transport {U W : Type} (e : U ≃ W) (P : Pairing W) : Pairing U where
  partner := e.symm ∘ P.partner ∘ e
  involutive u := by simp [Function.comp_def, P.involutive (e u)]
  ne u h := P.ne (e u) (by
    have h' := congrArg e h
    simpa only [Function.comp_apply, e.apply_symm_apply] using h')

theorem ofEven {U : Type} [Fintype U] (h : Even (Fintype.card U)) : Nonempty (Pairing U) := by
  obtain ⟨k,hk⟩ := h
  let e : U ≃ Fin k × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega)
  refine ⟨transport e
    ⟨fun u => (u.1,!u.2), fun u => by ext <;> simp, fun u h => ?_⟩⟩
  have hb := congrArg Prod.snd h
  cases h : u.2 <;> simp [h] at hb

private noncomputable def oppositePartner {U : Type} (P : U → Prop) [DecidablePred P]
    (e : {u // P u} ≃ {u // ¬ P u}) (u : U) : U :=
  if h : P u then (e ⟨u,h⟩).val else (e.symm ⟨u,h⟩).val

private theorem oppositePartner_iff {U : Type} (P : U → Prop) [DecidablePred P]
    (e : {u // P u} ≃ {u // ¬ P u}) (u : U) :
    P (oppositePartner P e u) ↔ ¬ P u := by
  by_cases h : P u
  · have hb := (e ⟨u,h⟩).property
    simp only [oppositePartner, dif_pos h]
    exact ⟨fun hu => (hb hu).elim, fun hu => (hu h).elim⟩
  · have hb := (e.symm ⟨u,h⟩).property
    simp only [oppositePartner,dif_neg h]
    exact ⟨fun _ => h, fun _ => hb⟩

theorem exists_opposite {U : Type} [Fintype U] (P : U → Prop) [DecidablePred P]
    (hcount : Fintype.card {u // P u} = Fintype.card {u // ¬ P u}) :
    ∃ p : Pairing U, ∀ u, P (p.partner u) ↔ ¬ P u := by
  classical
  let e : {u // P u} ≃ {u // ¬ P u} := Fintype.equivOfCardEq hcount
  have hI (u : U) : oppositePartner P e (oppositePartner P e u) = u := by
    by_cases hu : P u
    · have hnu := fun hp => ((oppositePartner_iff P e u).mp hp) hu
      dsimp only [oppositePartner] at hnu ⊢
      rw [dif_neg hnu]
      simp [hu]
    · have hpu := (oppositePartner_iff P e u).mpr hu
      dsimp only [oppositePartner] at hpu ⊢
      rw [dif_pos hpu]
      simp [hu]
  have hn (u : U) : oppositePartner P e u ≠ u := by
    intro h
    have hf := oppositePartner_iff P e u
    rw [h] at hf
    tauto
  exact ⟨⟨oppositePartner P e,hI,hn⟩, oppositePartner_iff P e⟩

end Pairing

variable {V : Type} [Fintype V] (a : V → ℤ)

private theorem coe_natAbs_int (z : ℤ) :
    (z.natAbs : ℤ) = if 0 < z then z else -z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n => simp; omega
  | negSucc n => simp

theorem sum_signed_units : (∑ u : Units a, if Positive a u then (1 : ℤ) else -1) = ∑ v, a v := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : 0 < a v
  · simp only [Positive,hv,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    exact (coe_natAbs_int (a v)).trans (if_pos hv)
  · simp only [Positive,hv,if_false,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_neg,mul_one]
    rw [(coe_natAbs_int (a v)).trans (if_neg hv), neg_neg]

theorem signed_count_difference :
    (Fintype.card {u : Units a // Positive a u} : ℤ) -
      (Fintype.card {u : Units a // ¬ Positive a u} : ℤ) = ∑ v, a v := by
  classical
  have hterm (u : Units a) :
      (if Positive a u then (1 : ℤ) else -1) =
      (if Positive a u then 1 else 0) - (if ¬ Positive a u then 1 else 0) := by
    by_cases hu : Positive a u <;> simp [hu]
  have h := sum_signed_units a
  simp_rw [hterm, Finset.sum_sub_distrib] at h
  simpa only [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero] using h

theorem card_units_eq_sign_counts :
    Fintype.card (Units a) = Fintype.card {u : Units a // Positive a u} +
      Fintype.card {u : Units a // ¬ Positive a u} := by
  rw [Fintype.card_subtype_compl]
  have h := Fintype.card_subtype_le (Positive a)
  omega

/-- In the ordinary case an even total defect yields a pairing of all signed units. -/
theorem ordinary_pairing (h : Even (∑ v, a v)) :
    Nonempty (Pairing (Units a)) := by
  obtain ⟨k,hk⟩ := h
  have hdiff := signed_count_difference a
  have hcard := card_units_eq_sign_counts a
  have he : Even (Fintype.card (Units a) : ℤ) :=
    ⟨(Fintype.card {u : Units a // ¬ Positive a u} : ℤ) + k, by omega⟩
  exact Pairing.ofEven ((Int.even_coe_nat _).mp he)

omit [Fintype V] in
/-- Opposite signs require distinct endpoints for an even switching path. -/
theorem opposite_sign_distinct_vertices {u v : Units a}
    (h : ¬ (Positive a u ↔ Positive a v)) : u.1 ≠ v.1 := by
  intro he
  exact h (by simp [Positive, he])

def flipSign (side : V → Bool) (v : V) : ℤ := if side v then a v else -a v

noncomputable def flipUnits (side : V → Bool) : Units a ≃ Units (flipSign a side) :=
  Equiv.sigmaCongrRight fun v => finCongr (by
    by_cases hv : side v = true <;> simp [flipSign,hv])

omit [Fintype V] in
private theorem positive_flip (side : V → Bool) (u : Units a) :
    Positive (flipSign a side) (flipUnits a side u) ↔
      (if side u.1 then Positive a u else ¬ Positive a u) := by
  change (0 < flipSign a side u.1) ↔ _
  have hu := unit_nonzero u
  cases hs : side u.1
  · simp [flipSign,Positive,hs]
    omega
  · simp [flipSign,Positive,hs]

theorem sum_flipSign (side : V → Bool) :
    (∑ v, flipSign a side v) =
      (∑ v ∈ univ.filter (fun v => side v = true), a v) -
      (∑ v ∈ univ.filter (fun v => side v = false), a v) := by
  have hv (v : V) :
      flipSign a side v =
        (if side v = true then a v else 0) - (if side v = false then a v else 0) := by
    cases he : side v <;> simp [flipSign,he]
  simp_rw [hv,Finset.sum_sub_distrib,Finset.sum_filter]

/-- In the bipartite case, signed balance on the two sides yields pairs for which
    equal original signs are on opposite sides, and differing signs on the same side. -/
theorem bipartite_pairing (side : V → Bool)
    (h : (∑ v ∈ univ.filter (fun v => side v = true), a v) =
      (∑ v ∈ univ.filter (fun v => side v = false), a v)) :
    ∃ p : Pairing (Units a), ∀ u, (Positive a u ↔ Positive a (p.partner u)) ↔
      side u.1 ≠ side (p.partner u).1 := by
  have hsum : (∑ v, flipSign a side v) = 0 := by rw [sum_flipSign, h, sub_self]
  have hc := signed_count_difference (flipSign a side)
  rw [hsum] at hc
  obtain ⟨p,hp⟩ := Pairing.exists_opposite (Positive (flipSign a side)) (by omega)
  let p' := Pairing.transport (flipUnits a side) p
  refine ⟨p', fun u => ?_⟩
  let v := p'.partner u
  have he : flipUnits a side v = p.partner (flipUnits a side u) := by
    simp [v,p',Pairing.transport]
  have hpair : Positive (flipSign a side) (flipUnits a side v) ↔
      ¬ Positive (flipSign a side) (flipUnits a side u) := by rw [he]; exact hp _
  rw [positive_flip, positive_flip] at hpair
  change (Positive a u ↔ Positive a v) ↔ side u.1 ≠ side v.1
  cases h₁ : side u.1 <;> cases h₂ : side v.1 <;> simp only [h₁,h₂,Bool.false_eq_true,
    ↓reduceIte, not_false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false] at hpair ⊢ <;> tauto

end Stiebitz.PaletteRepair

