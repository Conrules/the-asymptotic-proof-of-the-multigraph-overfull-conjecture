import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Counting forbidden internal vertex coordinates in fixed-endpoint walks. -/

open Finset
open scoped BigOperators Classical

namespace Stiebitz.PalettePathCounting

variable {V : Type} [Fintype V]

private def forget {k : ℕ} (i : Fin (k+1)) (f : Fin (k+1) → V) : Fin k → V :=
  fun j => f (i.succAbove j)

omit [Fintype V] in
private theorem eq_of_forget {k : ℕ} (i : Fin (k+1)) {f g : Fin (k+1) → V}
    (hforget : forget i f = forget i g) (hi : f i = g i) : f = g := by
  funext j
  by_cases h : j = i
  · rwa [h]
  · obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq h
    rw [← hb]
    exact congrFun hforget b

private theorem cardinality_of_forget_injective {k : ℕ} (i : Fin (k+1))
    (S : Finset (Fin (k+1) → V)) (h : Set.InjOn (forget (V := V) i) (↑S : Set (Fin (k+1) → V))) :
    S.card ≤ Fintype.card V ^ k := by
  have hc := Finset.card_le_univ (S.image (forget i))
  rwa [Finset.card_image_of_injOn h, Fintype.card_fun,Fintype.card_fin] at hc

/-- Fixing one internal vertex leaves one fewer independent vertex coordinate. -/
theorem card_fixed_coordinate {k : ℕ} (i : Fin (k+1)) (v : V) :
    (univ.filter (fun f : Fin (k+1) → V => f i = v)).card ≤ Fintype.card V ^ k := by
  apply cardinality_of_forget_injective i
  intro f hf g hg hfg
  exact eq_of_forget i hfg
    (((Finset.mem_filter.mp hf).2).trans ((Finset.mem_filter.mp hg).2).symm)

/-- Repeating at two distinct positions also loses one independent coordinate. -/
theorem card_repeated_coordinate {k : ℕ} {i j : Fin (k+1)} (hij : i ≠ j) :
    (univ.filter (fun f : Fin (k+1) → V => f i = f j)).card ≤ Fintype.card V ^ k := by
  apply cardinality_of_forget_injective i
  intro f hf g hg hfg
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hij.symm
  have hh : f j = g j := by rw [← hb]; exact congrFun hfg b
  exact eq_of_forget i hfg
    (((Finset.mem_filter.mp hf).2).trans (hh.trans ((Finset.mem_filter.mp hg).2).symm))

/-- The number of internal lists visiting a prescribed forbidden set at one position. -/
theorem card_coordinate_in {k : ℕ} (i : Fin (k+1)) (U : Finset V) :
    (univ.filter (fun f : Fin (k+1) → V => f i ∈ U)).card ≤ U.card * Fintype.card V ^ k := by
  have he : (univ.filter (fun f : Fin (k+1) → V => f i ∈ U)) =
      U.biUnion (fun v => univ.filter (fun f => f i = v)) := by
    ext f
    simp
  rw [he]
  calc
    _ ≤ ∑ v ∈ U, (univ.filter (fun f : Fin (k+1) → V => f i = v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ U, Fintype.card V ^ k := Finset.sum_le_sum (fun v _ => card_fixed_coordinate i v)
    _ = _ := by simp

/-- If the relation admits at most D first endpoints for each second endpoint, forcing
    two distinct internal coordinates to form a related pair costs one coordinate. -/
theorem card_related_coordinates {k : ℕ} {i j : Fin (k+1)} (hij : i ≠ j)
    (Adj : V → V → Prop) (D : ℕ)
    (hdeg : ∀ w, (univ.filter (fun v => Adj v w)).card ≤ D) :
    (univ.filter (fun f : Fin (k+1) → V => Adj (f i) (f j))).card ≤ Fintype.card V ^ k * D := by
  let S := univ.filter (fun f : Fin (k+1) → V => Adj (f i) (f j))
  let T (a : Fin k → V) := S.filter (fun f => forget i f = a)
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hij.symm
  have hfiber (a : Fin k → V) : (T a).card ≤ D := by
    have hi : Set.InjOn (fun f : Fin (k+1) → V => f i) (T a : Set (Fin (k+1) → V)) := by
      intro f hf g hg hh
      exact eq_of_forget i
        (((Finset.mem_filter.mp hf).2).trans ((Finset.mem_filter.mp hg).2).symm) hh
    have hsub : (T a).image (fun f : Fin (k+1) → V => f i) ⊆ univ.filter (fun v => Adj v (a b)) := by
      intro v hv
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hS,ha⟩ := Finset.mem_filter.mp hf
      have hrel := (Finset.mem_filter.mp hS).2
      have he : f j = a b := by rw [← hb]; exact congrFun ha b
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hrel⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hi] at hcard
    exact hcard.trans (hdeg _)
  have hS : S.card = ∑ a : Fin k → V, (T a).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  change S.card ≤ _
  rw [hS]
  calc
    _ ≤ ∑ _a : Fin k → V, D := Finset.sum_le_sum (fun a _ => hfiber a)
    _ = _ := by simp

/-- With endpoints fixed, eliminating all repeated internal vertices and all internal
    visits to either endpoint loses at most (k+1)(k+3)|V|^k from lists of length k+1. -/
theorem simple_internal_count {k : ℕ} (x y : V) (W : Finset (Fin (k+1) → V)) :
    W.card ≤ (W.filter (fun f => Function.Injective f ∧ ∀ i, f i ≠ x ∧ f i ≠ y)).card +
      (k+1)*(k+3)*Fintype.card V ^ k := by
  classical
  let valid := fun f : Fin (k+1) → V => Function.Injective f ∧ ∀ i, f i ≠ x ∧ f i ≠ y
  let index := ((Fin (k+1) × Fin (k+1)) ⊕ (Fin (k+1) × Bool))
  let rejected : index → Finset (Fin (k+1) → V) :=
    fun a => match a with
    | .inl (i,j) => if i = j then ∅ else univ.filter (fun f => f i = f j)
    | .inr (i,b) => univ.filter (fun f => f i = if b then x else y)
  have hbad : W.filter (fun f => ¬ valid f) ⊆ (univ : Finset index).biUnion rejected := by
    intro f hf
    have h := (Finset.mem_filter.mp hf).2
    by_cases hi : Function.Injective f
    · have h' : ∃ i, f i = x ∨ f i = y := by
        by_contra hn
        exact h ⟨hi,fun i => ⟨fun hx => hn ⟨i,Or.inl hx⟩, fun hy => hn ⟨i,Or.inr hy⟩⟩⟩
      obtain ⟨i,hi⟩ := h'
      rcases hi with hx | hy
      · exact Finset.mem_biUnion.mpr ⟨Sum.inr (i,true),Finset.mem_univ _,by simp [rejected,hx]⟩
      · exact Finset.mem_biUnion.mpr ⟨Sum.inr (i,false),Finset.mem_univ _,by simp [rejected,hy]⟩
    · rw [Function.Injective] at hi
      push Not at hi
      obtain ⟨i,j,hij,ij⟩ := hi
      exact Finset.mem_biUnion.mpr ⟨Sum.inl (i,j),Finset.mem_univ _,by simp [rejected,hij,ij]⟩
  have hB (a : index) : (rejected a).card ≤ Fintype.card V ^ k := by
    rcases a with ⟨i,j⟩ | ⟨i,b⟩
    · by_cases h : i = j
      · simp [rejected,h]
      · simpa [rejected,h] using card_repeated_coordinate (V := V) h
    · exact card_fixed_coordinate i (if b then x else y)
  have hn : ((univ : Finset index).biUnion rejected).card ≤
      (k+1)*(k+3)*Fintype.card V ^ k := by
    calc
      _ ≤ ∑ a : index, (rejected a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : index, Fintype.card V ^ k := Finset.sum_le_sum (fun a _ => hB a)
      _ = _ := by
        simp only [index, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_sum,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        ring
  have htotal := Finset.card_filter_add_card_filter_not valid (s := W)
  have hbound := (Finset.card_le_card hbad).trans hn
  change W.card ≤ (W.filter valid).card + _
  omega

end Stiebitz.PalettePathCounting

