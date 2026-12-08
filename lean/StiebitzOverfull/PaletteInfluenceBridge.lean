import StiebitzOverfull.PalettePathFamilies
import StiebitzOverfull.PalettePathSampling

/-! The natural path count bounds the real squared influences in the
product measure. The underlying path inventories coincide. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.PalettePathCounting

open Stiebitz.PalettePathSampling

variable {V : Type} [Fintype V]

theorem sum_sq_patternInfluence_scale (x y : V) (k L m : ℕ)
    (length_le : k + 2 ≤ L + 1) (order_le : Fintype.card V ≤ 2 * m)
    (W : Finset (Fin (k + 1) → V)) (simple : ∀ f ∈ W, InternalSimple x y f) :
    ∑ e : Sym2 V, (patternInfluence W (pathBundles x y) e) ^ 2 ≤
      ((L * (L + 1) * 2 ^ (2 * L - 1)) * m ^ (2 * k + 1) : ℕ) := by
  let total : ℕ := ∑ e : Sym2 V, (W.filter (fun f => e ∈ pathBundles x y f)).card ^ 2
  have htotal : total ≤ (L * (L + 1) * 2 ^ (2 * L - 1)) * m ^ (2 * k + 1) :=
    sum_sq_bundle_influence_scale x y k L m length_le order_le W simple
  have hcast : ∑ e : Sym2 V, (patternInfluence W (pathBundles x y) e) ^ 2 = (total : ℝ) := by
    dsimp only [total]
    push_cast
    apply sum_congr rfl
    intro e _
    unfold patternInfluence
    congr 1
  rw [hcast]
  exact_mod_cast htotal

#audit_mathlib_axioms sum_sq_patternInfluence_scale

end Stiebitz.PalettePathCounting
