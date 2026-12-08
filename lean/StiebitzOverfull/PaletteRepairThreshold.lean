import StiebitzOverfull.PaletteRepairPaths
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-! A common size threshold for the manuscript's greedy repairs. It depends
only on the length bound, endpoint and request budgets, and initial path
density. It is independent of how many times a split is repeated. -/

open Finset
open scoped Classical BigOperators

namespace Stiebitz.PaletteRepair

noncomputable def repairInternalCap (m : ℕ) : ℕ := ⌈(m : ℝ) ^ (5/6 : ℝ)⌉₊

private theorem sixth_root_pow {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    (a ^ (1/6 : ℝ)) ^ j = a ^ ((j : ℝ) / 6) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  ring

/-- The deterministic rejection bound is at most half the original path
lower bound for all admissible lengths and all sufficiently large orders. -/
theorem eventually_repair_loss_le (L : ℕ) {A C γ : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hγ : 0 < γ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    ∀ requests ends high vCount n : ℕ,
      (requests : ℝ) ≤ A * (m : ℝ) ^ (5/3 : ℝ) →
      (ends : ℝ) ≤ C * (m : ℝ) ^ (2/3 : ℝ) →
      repairInternalCap m * high ≤ L * requests →
      vCount ≤ 2 * m → 0 < n → n ≤ L →
      ((((n * high + (n+1) * (2 * repairInternalCap m + ends)) * vCount ^ (n-1) : ℕ) : ℝ)) ≤
        γ / 2 * (m : ℝ) ^ n := by
  let D : ℝ := (L : ℝ) * ((L : ℝ) * A) + ((L : ℝ) + 1) * (4+C)
  let K : ℝ := D * 2 ^ L
  have hD : 0 ≤ D := by positivity
  have hK : 0 ≤ K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((2*K / γ) ^ 6)
  refine ⟨max 1 N, le_max_left .., ?_⟩
  intro m hm requests ends high vCount n hrequests hends hhigh hV hn hL
  have hm₁n : 1 ≤ m := (le_max_left 1 N).trans hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm₁n
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  let r : ℝ := (m : ℝ) ^ (1/6 : ℝ)
  have hr₁ : 1 ≤ r := Real.one_le_rpow hm₁ (by norm_num)
  have hr₀ : 0 ≤ r := by linarith only [hr₁]
  have hrpos : 0 < r := by linarith only [hr₁]
  have hr5pos : 0 < r^5 := pow_pos hrpos _
  have hr5one : 1 ≤ r^5 := one_le_pow₀ hr₁
  have hr₆ : r^6 = m := by
    dsimp only [r]
    rw [sixth_root_pow hm₀]
    norm_num
  have hr₅ : r^5 = (m : ℝ) ^ (5/6 : ℝ) := by
    dsimp only [r]
    rw [sixth_root_pow hm₀]
    norm_num
  have hr₄ : r^4 = (m : ℝ) ^ (2/3 : ℝ) := by
    dsimp only [r]
    rw [sixth_root_pow hm₀]
    norm_num
  have hr₁₀ : r^5 * r^5 = (m : ℝ) ^ (5/3 : ℝ) := by
    rw [← pow_add]
    dsimp only [r]
    rw [sixth_root_pow hm₀]
    norm_num
  let T := repairInternalCap m
  have hTlow : r^5 ≤ (T : ℝ) := by
    simpa only [T, repairInternalCap, hr₅] using (Nat.le_ceil ((m : ℝ) ^ (5/6 : ℝ)))
  have hThi : (T : ℝ) ≤ 2*r^5 := by
    have ht : (⌈r^5⌉₊ : ℝ) < r^5+1 := Nat.ceil_lt_add_one hr5pos.le
    have ht' : (T : ℝ) < r^5+1 := by simpa only [T, repairInternalCap, hr₅] using ht
    linarith only [ht', hr5one]
  have hcount : (T : ℝ) * high ≤ (L : ℝ) * requests := by exact_mod_cast hhigh
  have hrequest : (requests : ℝ) ≤ A * (r^5 * r^5) := by rwa [hr₁₀]
  have hcastL : (0 : ℝ) ≤ L := by positivity
  have hhigh' : (high : ℝ) ≤ (L : ℝ) * A * r^5 := by
    apply (mul_le_mul_iff_right₀ hr5pos).mp
    calc
      r^5 * (high : ℝ) ≤ (T : ℝ) * high := mul_le_mul_of_nonneg_right hTlow (by positivity)
      _ ≤ (L : ℝ) * requests := hcount
      _ ≤ (L : ℝ) * (A * (r^5 * r^5)) := mul_le_mul_of_nonneg_left hrequest hcastL
      _ = r^5 * ((L : ℝ) * A * r^5) := by ring
  have hrpow : r^4 ≤ r^5 := pow_le_pow_right₀ hr₁ (by omega)
  have hc4 : (ends : ℝ) ≤ C * r^4 := by rwa [hr₄]
  have hends' : (ends : ℝ) ≤ C * r^5 := hc4.trans (mul_le_mul_of_nonneg_left hrpow hC)
  have hΔ : (2 : ℝ) * T + ends ≤ (4+C) * r^5 := by linarith only [hends', hThi]
  have hLn : (n : ℝ) ≤ L := by exact_mod_cast hL
  have coeff : (n : ℝ)*high + (n+1)*((2 : ℝ)*T + ends) ≤ D*r^5 := by
    calc
      _ ≤ (L : ℝ) * ((L : ℝ) * A * r^5) + ((L : ℝ)+1) * ((4+C)*r^5) := by
        apply add_le_add
        · exact mul_le_mul hLn hhigh' (by positivity) hcastL
        · exact mul_le_mul (by linarith only [hLn]) hΔ (by positivity) (by positivity)
      _ = _ := by dsimp [D]; ring
  have hMc : (N : ℝ) ≤ m := by exact_mod_cast (le_max_right 1 N).trans hm
  have hBig : 2*K / γ ≤ r := by
    by_contra! hneg
    have hpow := pow_lt_pow_left₀ hneg hr₀ (by decide : 6 ≠ 0)
    rw [hr₆] at hpow
    linarith only [hpow, hMc, hN]
  have hKbig : K ≤ (γ/2)*r := by
    have h := (div_le_iff₀ hγ).mp hBig
    nlinarith only [h]
  have hmV : (vCount : ℝ) ≤ 2 * m := by exact_mod_cast hV
  have hvpow : (vCount : ℝ) ^ (n-1) ≤ (2 * (m : ℝ)) ^ (n-1) :=
    pow_le_pow_left₀ (by positivity) hmV _
  have htwo : (2 : ℝ)^(n-1) ≤ 2^L := pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul : (m : ℝ) * (m : ℝ) ^ (n-1) = (m : ℝ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  push_cast
  change ((n : ℝ)*high + (n+1)*((2 : ℝ)*T+ends)) * (vCount : ℝ)^(n-1) ≤ _
  calc
    _ ≤ D*r^5 * (2 * (m : ℝ))^(n-1) := mul_le_mul coeff hvpow (by positivity) (by positivity)
    _ = (D*r^5 * (2 : ℝ)^(n-1)) * (m : ℝ)^(n-1) := by rw [mul_pow]; ring
    _ ≤ (D*r^5 * (2 : ℝ)^L) * (m : ℝ)^(n-1) := by gcongr
    _ = (K*r^5) * (m : ℝ)^(n-1) := by dsimp [K]; ring
    _ ≤ ((γ/2)*r*r^5) * (m : ℝ)^(n-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKbig hr5pos.le) (by positivity)
    _ = (γ/2) * (m : ℝ)^n := by
      rw [mul_assoc (γ/2) r (r^5), ← pow_succ', hr₆, mul_assoc, hmul]

#audit_mathlib_axioms eventually_repair_loss_le

open PalettePathCounting

/-- For all large blocks, the original families admit one path per request
with no unordered pair reused. Any comparison family of the same guaranteed
density retains at least half its lower bound after discarding used pairs.
The endpoint bound includes two occurrences for a closed request. -/
theorem schedule_dense_palette_repairs (L : ℕ) {A C γ : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hγ : 0 < γ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {V J : Type} [Fintype V] [Fintype J] (m B : ℕ),
      m₀ ≤ m → Fintype.card V ≤ 2*m →
      (Fintype.card J : ℝ) ≤ A * (m : ℝ) ^ (5/3 : ℝ) →
      (B : ℝ) ≤ C * (m : ℝ) ^ (2/3 : ℝ) →
      ∀ (n : J → ℕ) (x y : J → V) (F : ∀ j, Finset (Fin (n j) → V)),
      (∀ j, 2 ≤ n j ∧ n j ≤ L) →
      (∀ j f, f ∈ F j → InternalSimple (x j) (y j) f) →
      (∀ v, (∑ j, endpointLoad (x j) (y j) v) ≤ B) →
      (∀ j, γ * (m : ℝ) ^ (n j) ≤ (F j).card) →
      ∃ paths : ∀ j, Fin (n j) → V,
        (∀ j, paths j ∈ F j) ∧
        (∀ j, Function.Injective (pathEdge (x j) (y j) (paths j))) ∧
        (∀ i j, i ≠ j → Disjoint (pathBundles (x i) (y i) (paths i)) (pathBundles (x j) (y j) (paths j))) ∧
        let used := usedBundles (fun j f => pathBundles (x j) (y j) f) univ paths
        (∀ v, (used ∩ pairIncidence v).card ≤ 2 * repairInternalCap m + B) ∧
        ∀ (k : ℕ) (u v : V) (W : Finset (Fin k → V)), 0 < k → k ≤ L →
          γ * (m : ℝ) ^ k ≤ W.card →
          γ / 2 * (m : ℝ) ^ k ≤ ((W.filter (fun f => Disjoint (pathBundles u v f) used)).card : ℝ) := by
  obtain ⟨m₀,hm₀,small⟩ := eventually_repair_loss_le L hA hC hγ
  refine ⟨m₀, hm₀, ?_⟩
  intro V J _ _ m B hm hV hJ hB n x y F hlen hsimple hend hF
  let T := repairInternalCap m
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast (Nat.succ_le_iff.mp (hm₀.trans hm))
  have hsize (j : J) (h : ℕ) (hh : T*h ≤ L*Fintype.card J) :
      (n j * h + (n j+1)*(2*T+B)) * Fintype.card V^(n j-1) < (F j).card := by
    have hlen₀ : 0 < n j := by have := (hlen j).1; omega
    have hbound := small m hm (Fintype.card J) B h (Fintype.card V) (n j) hJ hB hh hV hlen₀ (hlen j).2
    have hhalf : γ/2 * (m : ℝ)^(n j) < γ * (m : ℝ)^(n j) :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hmpos _)
    have hlt := hbound.trans_lt (hhalf.trans_le (hF j))
    exact_mod_cast hlt
  obtain ⟨paths, hfit, hinj, hdisj, hdeg⟩ :=
    schedule_simple_palette_repairs L T B n x y F hlen hsimple hend hsize
  let used := usedBundles (fun j f => pathBundles (x j) (y j) f) univ paths
  refine ⟨paths, hfit, hinj, hdisj, hdeg, ?_⟩
  intro k u v W hk hkL hW
  have hzero : T * 0 ≤ L * Fintype.card J := by simp
  have hloss := small m hm (Fintype.card J) B 0 (Fintype.card V) k hJ hB hzero hV hk hkL
  have hcount := card_paths_after_avoidance hk u v W ∅ used (2*T+B) hdeg
  let surviving := W.filter (fun f => Disjoint (pathBundles u v f) used)
  have hcount' : W.card ≤ surviving.card + ((k+1)*(2*T+B)) * Fintype.card V^(k-1) := by
    simpa [surviving] using hcount
  have hreal : (W.card : ℝ) ≤ surviving.card +
      (((k+1)*(2*T+B)) * Fintype.card V^(k-1) : ℕ) := by exact_mod_cast hcount'
  have hloss' : ((((k+1)*(2*T+B)) * Fintype.card V^(k-1) : ℕ) : ℝ) ≤ γ/2 * (m : ℝ)^k := by
    simpa [T] using hloss
  change γ/2 * (m : ℝ)^k ≤ (surviving.card : ℝ)
  linarith only [hreal, hloss', hW]

#audit_mathlib_axioms schedule_dense_palette_repairs

end Stiebitz.PaletteRepair
