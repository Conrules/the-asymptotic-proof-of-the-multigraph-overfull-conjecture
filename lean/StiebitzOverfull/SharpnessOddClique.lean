import StiebitzOverfull.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The round-robin decomposition of an odd complete block, with parallel layers. -/

namespace Stiebitz.OddClique

abbrev Pair (s : ℕ) := {p : ZMod s × ZMod s // p.1.val < p.2.val}
abbrev Copy (s μ : ℕ) := Pair s × Fin μ
abbrev Slot (s μ : ℕ) := ZMod s × Fin μ

def graph (s μ : ℕ) : Multigraph (ZMod s) (Copy s μ) where
  tail e := e.1.val.1
  head e := e.1.val.2
  loopless e h := (ne_of_lt e.1.property) (congrArg ZMod.val h)

/-- Order two distinct vertices by their least nonnegative representatives. -/
def orderedPair {s : ℕ} [NeZero s] (u v : ZMod s) (huv : u ≠ v) : Pair s :=
  if h : u.val < v.val then ⟨(u, v), h⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt h)
    (fun hvu => huv ((ZMod.val_injective s hvu).symm))⟩

theorem orderedPair_endpoints {s : ℕ} [NeZero s] (u v : ZMod s) (huv : u ≠ v) :
    let e := orderedPair u v huv
    (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u) := by
  dsimp only
  unfold orderedPair
  split <;> simp

theorem orderedPair_unique {s : ℕ} [NeZero s] (e : Pair s) {u v : ZMod s} (huv : u ≠ v)
    (he : (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)) :
    e = orderedPair u v huv := by
  rcases e with ⟨⟨a, b⟩, hab⟩
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change a = u at h1
    change b = v at h2
    subst a
    subst b
    simp [orderedPair, hab]
  · change a = v at h1
    change b = u at h2
    subst a
    subst b
    simp [orderedPair, not_lt_of_gt hab]

/-- For odd order, the natural number `(s+1)/2` is inverse to two in the cyclic group. -/
theorem twice_half {s : ℕ} (hs : Odd s) : (2 : ZMod s) * (((s + 1) / 2 : ℕ) : ZMod s) = 1 := by
  have hn : 2 * ((s + 1) / 2) = s + 1 := by
    obtain ⟨j, hj⟩ := hs
    omega
  have hz := congrArg (fun x : ℕ => (x : ZMod s)) hn
  simpa using hz

private theorem double_injective {s : ℕ} (hs : Odd s) :
    Function.Injective (fun x : ZMod s => 2 * x) := by
  intro a b hab
  let k : ZMod s := (((s + 1) / 2 : ℕ) : ZMod s)
  calc
    a = k * (2 * a) := by rw [← mul_assoc, mul_comm k, twice_half hs, one_mul]
    _ = k * (2 * b) := congrArg (k * ·) hab
    _ = b := by rw [← mul_assoc, mul_comm k, twice_half hs, one_mul]

/-- The first coordinate is the omitted vertex and the second is the copy layer. -/
def slot {s μ : ℕ} (e : Copy s μ) : Slot s μ :=
  ((((s + 1) / 2 : ℕ) : ZMod s) * (e.1.val.1 + e.1.val.2), e.2)

theorem slot_eq_iff {s μ : ℕ} (hs : Odd s) (e : Copy s μ) (z : ZMod s) (i : Fin μ) :
    slot e = (z, i) ↔ e.1.val.1 + e.1.val.2 = 2 * z ∧ e.2 = i := by
  have hm : 2 * (slot e).1 = e.1.val.1 + e.1.val.2 := by
    change 2 * (_ * _) = _
    rw [← mul_assoc, twice_half hs, one_mul]
  constructor
  · intro he
    rw [he] at hm
    exact ⟨hm.symm, congrArg Prod.snd he⟩
  · rintro ⟨hz, hi⟩
    exact Prod.ext (double_injective hs (hm.trans hz)) hi

/-- The matching of a slot never uses the vertex it omits. -/
theorem not_incides_omitted {s μ : ℕ} (hs : Odd s) {e : Copy s μ}
    {z : ZMod s} {i : Fin μ} (he : slot e = (z, i)) : ¬ (graph s μ).Incides z e := by
  intro hinc
  have hm := ((slot_eq_iff hs e z i).mp he).1
  rcases hinc with ha | hb
  · change e.1.val.1 = z at ha
    apply (graph s μ).loopless e
    change e.1.val.1 = e.1.val.2
    linear_combination 2 * ha - hm
  · change e.1.val.2 = z at hb
    apply (graph s μ).loopless e
    change e.1.val.1 = e.1.val.2
    linear_combination hm - 2 * hb

/-- In any fixed slot, every vertex other than the omitted one meets exactly one copy. -/
theorem existsUnique_incides_slot {s μ : ℕ} [NeZero s] (hs : Odd s)
    (v z : ZMod s) (i : Fin μ) (hvz : v ≠ z) :
    ∃! e : Copy s μ, (graph s μ).Incides v e ∧ slot e = (z, i) := by
  let w := 2 * z - v
  have hvw : v ≠ w := by
    intro he
    apply hvz
    apply double_injective hs
    dsimp [w] at he
    linear_combination he
  let e : Copy s μ := (orderedPair v w hvw, i)
  have he := orderedPair_endpoints v w hvw
  have hv : (graph s μ).Incides v e := he.imp And.left And.right
  have hslot : slot e = (z, i) := by
    apply (slot_eq_iff hs e z i).mpr
    constructor
    · change (orderedPair v w hvw).val.1 + (orderedPair v w hvw).val.2 = 2 * z
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [w, add_sub_cancel, add_comm]
    · rfl
  refine ⟨e, ⟨hv, hslot⟩, ?_⟩
  rintro f ⟨hfv, hfs⟩
  obtain ⟨hm, hlayer⟩ := (slot_eq_iff hs f z i).mp hfs
  apply Prod.ext
  · change f.1 = orderedPair v w hvw
    apply orderedPair_unique f.1 hvw
    rcases hfv with hleft | hright
    · change f.1.val.1 = v at hleft
      refine Or.inl ⟨hleft, ?_⟩
      unfold w
      linear_combination hm - hleft
    · change f.1.val.2 = v at hright
      refine Or.inr ⟨?_, hright⟩
      unfold w
      linear_combination hm - hright
  · exact hlayer

end Stiebitz.OddClique

