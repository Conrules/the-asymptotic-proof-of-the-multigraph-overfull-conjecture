import Mathlib.Tactic
import Mathlib.Algebra.Ring.Parity

namespace Stiebitz

/-! Integer estimates in the regular completion of a dense multigraph. -/

/-- The least even integer `t` with `q / μ + 2 ≤ t`, where the quotient in
that inequality is rational.  `n % 2` is the additional parity vertex. -/
theorem exists_evenPadding (n q μ : ℕ) (hμ : 0 < μ) (hq : 0 < q)
    (hn : μ * n ≤ 4 * q) :
    ∃ t : ℕ, Even t ∧ q + 2 * μ ≤ μ * t ∧ μ * t < q + 4 * μ ∧
      Even (n + t + n % 2) ∧ 4 * μ * (n + t + n % 2) ≤ 20 * q + 19 * μ := by
  let j := (q - 1) / (2 * μ)
  let t := 2 * (j + 2)
  have hmod : (q - 1) % (2 * μ) < 2 * μ := Nat.mod_lt _ (by omega)
  have hdecomp : (q - 1) % (2 * μ) + 2 * μ * j = q - 1 :=
    Nat.mod_add_div _ _
  have hμt : μ * t = 2 * μ * j + 4 * μ := by dsimp [t]; ring
  have hlow : q + 2 * μ ≤ μ * t := by omega
  have hhigh : μ * t < q + 4 * μ := by omega
  have hEven : Even t := by
    refine ⟨j + 2, ?_⟩
    dsimp [t]
    omega
  have hpar : Even (n + t + n % 2) := by
    refine ⟨n / 2 + j + 2 + n % 2, ?_⟩
    dsimp [t]
    omega
  refine ⟨t, hEven, hlow, hhigh, hpar, ?_⟩
  have hsum : 4 * μ * (n + t + n % 2) =
      4 * (μ * n) + 4 * (μ * t) + 4 * (μ * (n % 2)) := by ring
  rw [hsum]
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · simp only [heven, mul_zero, add_zero]
    omega
  · simp only [hodd, mul_one]
    by_cases hnear : 4 * (μ * t) ≤ 4 * q + 15 * μ
    · omega
    have hmul : μ * (n + 15) < μ * (4 * t) := by
      calc
        _ = μ * n + 15 * μ := by ring
        _ < 4 * (μ * t) := by omega
        _ = _ := by ring
    have ht' : n + 15 < 4 * t := Nat.lt_of_mul_lt_mul_left hmul
    have ht'' : n + 17 ≤ 4 * t := by omega
    have hgap := Nat.mul_le_mul_left μ ht''
    have hgap' : μ * n + 17 * μ ≤ 4 * (μ * t) := by
      calc
        _ = μ * (n + 17) := by ring
        _ ≤ μ * (4 * t) := hgap
        _ = _ := by ring
    omega

/-- Summing the at most four nonsingleton deficit groups and bounding the
singleton contribution by the maximum of its quadratic. -/
theorem scaled_deficit_bound (q μ B Blarge Bsingle p : ℕ)
    (hB : B ≤ Blarge + Bsingle) (hlarge : Blarge ≤ 4 * q)
    (hsingle : Bsingle + μ * p * p ≤ p * (q + μ)) :
    4 * μ * B ≤ q * q + 18 * μ * q + μ * μ := by
  have h₁ := Nat.mul_le_mul_left (4 * μ) hB
  have h₂ := Nat.mul_le_mul_left (4 * μ) hlarge
  have h₃ := Nat.mul_le_mul_left (4 * μ) hsingle
  have h₄ : 0 ≤ ((q : ℤ) + (μ : ℤ) - 2 * (μ : ℤ) * (p : ℤ)) ^ 2 := sq_nonneg _
  zify at h₁ h₂ h₃ ⊢
  nlinarith only [h₁, h₂, h₃, h₄]

/-- A load of at most the rounded-up average after assigning the old
deficit slots is at most `q / 4 + 5 μ`. -/
theorem scaled_load_bound (q μ B t c : ℕ) (hμ : 0 < μ)
    (ht : q + 2 * μ ≤ μ * t)
    (hB : 4 * μ * B ≤ q * q + 18 * μ * q + μ * μ)
    (hc : c * t ≤ B + t) : 4 * c ≤ q + 20 * μ := by
  have hμ₁ : 1 ≤ μ := hμ
  have hfactor : 4 ≤ q + 20 * μ := by omega
  have hmono := Nat.mul_le_mul_right (q + 20 * μ - 4) ht
  have hpoly : q * q + 18 * μ * q + μ * μ + (q + 2 * μ) * 4 ≤
      (q + 2 * μ) * (q + 20 * μ) := by
    have hqμ := Nat.mul_le_mul_left q hμ₁
    have hμμ := Nat.mul_le_mul_left μ hμ₁
    nlinarith only [hqμ, hμμ, Nat.zero_le (μ * μ)]
  have hc' := Nat.mul_le_mul_left (4 * μ) hc
  have hdecomp : (q + 20 * μ - 4) + 4 = q + 20 * μ := Nat.sub_add_cancel hfactor
  have hdecompL := congrArg ((q + 2 * μ) * ·) hdecomp
  have hdecompR := congrArg ((μ * t) * ·) hdecomp
  have hfinal : (μ * t) * (4 * c) ≤ (μ * t) * (q + 20 * μ) := by
    nlinarith only [hc', hmono, hB, hpoly, hdecompL, hdecompR]
  have hpos : 0 < μ * t := by omega
  exact Nat.le_of_mul_le_mul_left hfinal hpos

/-- The uniform load is strictly less than half the colour budget. -/
theorem load_lt_half (q μ c : ℕ) (hμ : 0 < μ) (hD : 64 * μ ≤ q)
    (hc : 4 * c ≤ q + 20 * μ) : 2 * c < q := by omega

/-- For shores of at least two new vertices, the new-new edges alone give
enough cut edges.  Each new vertex has at most `c` old incidences and at
most `μ * (k - 1)` incidences to the other new vertices on its shore. -/
theorem fresh_cut_bound (q μ c k t : ℕ) (hD : 64 * μ ≤ q)
    (hc : 4 * c ≤ q + 20 * μ) (hk : 2 ≤ k) (hhalf : 2 * k ≤ t)
    (ht : μ * t < q + 4 * μ) : q ≤ k * (q - c - μ * (k - 1)) := by
  let m := μ * (k - 1)
  change q ≤ k * (q - c - m)
  by_cases hk' : k ≤ 7
  · have hm : m ≤ μ * 6 := Nat.mul_le_mul_left μ (by omega)
    have hsmall : q ≤ 2 * (q - c - m) := by omega
    exact hsmall.trans (Nat.mul_le_mul_right _ hk)
  · have h8 : 8 ≤ k := by omega
    have hmono := Nat.mul_le_mul_left μ hhalf
    have hsplit : μ * (2 * k) = 2 * m + 2 * μ := by
      have hkdec : k - 1 + 1 = k := by omega
      have hd := congrArg (μ * ·) hkdec
      dsimp [m]
      rw [Nat.mul_add, Nat.mul_one] at hd
      nlinarith only [hd]
    have hlarge : q ≤ 8 * (q - c - m) := by omega
    exact hlarge.trans (Nat.mul_le_mul_right _ h8)

end Stiebitz
