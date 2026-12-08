import StiebitzOverfull.PalettePathSampling

/-! The finite law of the manuscript's simple-layer sample. A bundle may
have multiplicity zero, in which case its coordinate has one empty choice. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace Stiebitz.PaletteLayerSample

open PaletteLayerProbability PalettePathSampling

/-- The occupied layer set of one bundle. -/
def LayerChoice (t a : ℕ) := ↥(layerChoices (I := Fin t) a)

instance (t a : ℕ) : Fintype (LayerChoice t a) :=
  inferInstanceAs (Fintype ↥(layerChoices (I := Fin t) a))

instance (t a : ℕ) : MeasurableSpace (LayerChoice t a) := ⊤

instance (t a : ℕ) : MeasurableSingletonClass (LayerChoice t a) := ⟨fun _ => trivial⟩

def LayerChoice.occupied {t a : ℕ} (x : LayerChoice t a) : Finset (Fin t) :=
  (show ↥(layerChoices (I := Fin t) a) from x).val

theorem LayerChoice.occupied_mem {t a : ℕ} (x : LayerChoice t a) :
    x.occupied ∈ layerChoices a :=
  (show ↥(layerChoices (I := Fin t) a) from x).property

@[simp] theorem LayerChoice.occupied_card {t a : ℕ} (x : LayerChoice t a) : x.occupied.card = a :=
  (mem_powersetCard.mp x.occupied_mem).2

theorem LayerChoice.nonempty {t a : ℕ} (ha : a ≤ t) : Nonempty (LayerChoice t a) := by
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin t))) (by simpa using ha)
  exact ⟨⟨s, mem_powersetCard.mpr ⟨hs, hc⟩⟩⟩

@[simp] theorem card_layerChoice (t a : ℕ) :
    Fintype.card (LayerChoice t a) = (layerChoices (I := Fin t) a).card :=
  Fintype.card_coe _

/-- Forget the copy identifiers in an injection into the simple layers. -/
def LayerChoice.ofInjection {t a : ℕ} (f : Fin a ↪ Fin t) : LayerChoice t a :=
  ⟨univ.map f, mem_powersetCard.mpr ⟨subset_univ _, by simp⟩⟩

private noncomputable def LayerChoice.injectionFiberEquiv {t a : ℕ} (S : LayerChoice t a) :
    {f : Fin a ↪ Fin t // ofInjection f = S} ≃ (Fin a ≃ ↥S.occupied) := by
  classical
  let toEquiv (f : {f : Fin a ↪ Fin t // ofInjection f = S}) : Fin a ≃ ↥S.occupied :=
    Equiv.ofBijective
      (fun i => ⟨f.val i, by
        rw [← (congrArg LayerChoice.occupied f.property)]
        exact mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => f.val.injective (congrArg Subtype.val h), fun x => by
        let value : Fin t := x.val
        have hx : value ∈ S.occupied := x.property
        rw [← (congrArg LayerChoice.occupied f.property)] at hx
        change value ∈ univ.map f.val at hx
        obtain ⟨i, _, hi⟩ := mem_map.mp hx
        exact ⟨i, Subtype.ext hi⟩⟩
  let toInjection (g : Fin a ≃ ↥S.occupied) : Fin a ↪ Fin t :=
    g.toEmbedding.trans (Function.Embedding.subtype (· ∈ S.occupied))
  have hset (g : Fin a ≃ ↥S.occupied) : ofInjection (toInjection g) = S := by
    apply Subtype.ext
    ext i
    change i ∈ univ.map (toInjection g) ↔ i ∈ S.occupied
    constructor
    · rintro hi
      obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      exact (g j).property
    · intro hi
      exact mem_map.mpr ⟨g.symm ⟨i, hi⟩, mem_univ _, congrArg Subtype.val (g.apply_symm_apply _)⟩
  refine ⟨toEquiv, fun g => ⟨toInjection g, hset g⟩, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    ext i
    rfl
  · intro g
    ext i
    rfl

/-- Equal fibre sizes identify uniform occupied subsets with the image
law of uniformly injecting labelled copies into the layers. -/
theorem card_injections_with_occupied_layers {t a : ℕ} (S : LayerChoice t a) :
    Fintype.card {f : Fin a ↪ Fin t // LayerChoice.ofInjection f = S} = a.factorial := by
  classical
  let e : Fin a ≃ ↥S.occupied := Fintype.equivOfCardEq (by simp)
  rw [Fintype.card_congr S.injectionFiberEquiv, Fintype.card_equiv e, Fintype.card_fin]

/-- Uniform probability measure on a nonempty finite alphabet. -/
noncomputable def uniformMeasure (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A] : Measure A :=
  (PMF.uniformOfFintype A).toMeasure

instance (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A] :
    IsProbabilityMeasure (uniformMeasure A) := by
  unfold uniformMeasure
  infer_instance

theorem uniformMeasure_real {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (S : Set A) [Fintype S] :
    (uniformMeasure A).real S = (Fintype.card S : ℝ) / Fintype.card A := by
  rw [measureReal_def, uniformMeasure, PMF.toMeasure_uniformOfFintype_apply S (Set.toFinite S).measurableSet,
    ENNReal.toReal_div]
  simp

/-- The requested pattern on one bundle. -/
inductive Requirement (t : ℕ)
  | present (i : Fin t)
  | exclusive (i j : Fin t)

def Requirement.satisfied {t : ℕ} : Requirement t → Finset (Fin t) → Prop
  | .present i, S => i ∈ S
  | .exclusive i j, S => i ∈ S ∧ j ∉ S

def Requirement.event {t a : ℕ} (r : Requirement t) : Set (LayerChoice t a) :=
  {x | r.satisfied x.occupied}

private noncomputable def accepted {t : ℕ} (a : ℕ) (r : Requirement t) : Finset (Finset (Fin t)) :=
  (layerChoices a).filter r.satisfied

private theorem card_requirement_event {t a : ℕ} (r : Requirement t) :
    Fintype.card (r.event (a := a)) = (accepted a r).card := by
  classical
  let e : (r.event (a := a)) ≃ ↥(accepted a r) :=
    { toFun := fun x => ⟨x.val.occupied, mem_filter.mpr ⟨x.val.occupied_mem, x.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem present_measure {t a : ℕ} (ha : a ≤ t) [Nonempty (LayerChoice t a)] (i : Fin t) :
    (uniformMeasure (LayerChoice t a)).real ((Requirement.present i).event) = (a : ℝ) / t := by
  classical
  have he : accepted a (Requirement.present i) = presentChoices a i := by
    ext S
    simp [accepted, presentChoices, Requirement.satisfied]
  rw [uniformMeasure_real, card_requirement_event, card_layerChoice, he]
  rcases Nat.eq_zero_or_pos a with rfl | h
  · simp [presentChoices, layerChoices, Finset.powersetCard_zero]
  · simpa only [Fintype.card_fin] using present_probability a h (by simpa using ha) i

theorem exclusive_measure_lower {t a : ℕ} (ha : 0 < a) (hat : a < t) [Nonempty (LayerChoice t a)]
    {i j : Fin t} (hne : i ≠ j) :
    (1 : ℝ) / t ≤ (uniformMeasure (LayerChoice t a)).real ((Requirement.exclusive i j).event) := by
  classical
  have he : accepted a (Requirement.exclusive i j) = exclusiveChoices a i j := by
    ext S
    simp [accepted, exclusiveChoices, Requirement.satisfied]
  rw [uniformMeasure_real, card_requirement_event, card_layerChoice, he]
  change (1 : ℝ) / t ≤ exclusiveProbability a i j
  simpa only [Fintype.card_fin] using one_div_le_exclusive_probability a ha (by simpa using hat) hne

/-- The assumptions guaranteeing hit probability at least one reciprocal of
the layer count. For an exclusive request its two layer indices are distinct. -/
def Requirement.valid {t : ℕ} (a : ℕ) : Requirement t → Prop
  | .present _ => 0 < a ∧ a ≤ t
  | .exclusive i j => 0 < a ∧ a < t ∧ i ≠ j

theorem Requirement.measure_lower {t a : ℕ} (r : Requirement t) [Nonempty (LayerChoice t a)]
    (h : r.valid a) : (1 : ℝ) / t ≤ (uniformMeasure (LayerChoice t a)).real r.event := by
  cases r with
  | present i =>
    obtain ⟨apos, ha⟩ := h
    rw [present_measure ha i]
    exact div_le_div_of_nonneg_right (by exact_mod_cast apos) (by positivity)
  | exclusive i j => exact exclusive_measure_lower h.1 h.2.1 h.2.2

variable {I : Type*} [DecidableEq I] {X : I → Type*}

/-- The number of selected coordinates satisfying their individual event. -/
noncomputable def coordinateCount (row : Finset I) (s : (i : I) → Set (X i))
    (x : ∀ i, X i) : ℕ :=
  (row.filter fun i => x i ∈ s i).card

omit [DecidableEq I] in
private theorem coordinate_eq_pattern (row : Finset I) (s : (i : I) → Set (X i))
    (x : ∀ i, X i) : coordinateCount row s x = patternCount row (fun i => {i}) (fun _ => s) x := by
  classical
  unfold coordinateCount patternCount
  congr 1
  ext i
  simp

theorem coordinateCount_bounded_change (row : Finset I) (s : (i : I) → Set (X i))
    (i : I) (x y : ∀ i, X i) (off : ∀ j, j ≠ i → x j = y j) :
    |(coordinateCount row s x : ℝ) - coordinateCount row s y| ≤ if i ∈ row then 1 else 0 := by
  rw [coordinate_eq_pattern row s x, coordinate_eq_pattern row s y]
  apply (patternCount_bounded_change row (fun j => {j}) (fun _ => s) i x y off).trans
  have eq : row.filter (fun j => i ∈ ({j} : Finset I)) =
      (if i ∈ row then {i} else ∅) := by
    ext j
    by_cases hi : i ∈ row <;> simp [hi, eq_comm] <;> aesop
  rw [patternInfluence, eq]
  split_ifs <;> simp

variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableSingletonClass (X i)]

omit [DecidableEq I] in
theorem integral_coordinateCount (μ : (i : I) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (row : Finset I) (s : (i : I) → Set (X i)) :
    (∫ x, (coordinateCount row s x : ℝ) ∂Measure.pi μ) =
      ∑ i ∈ row, (μ i).real (s i) := by
  simp_rw [coordinate_eq_pattern row s]
  rw [integral_patternCount]
  simp

#audit_mathlib_axioms present_measure
#audit_mathlib_axioms card_injections_with_occupied_layers
#audit_mathlib_axioms Requirement.measure_lower
#audit_mathlib_axioms coordinateCount_bounded_change
#audit_mathlib_axioms integral_coordinateCount

end Stiebitz.PaletteLayerSample
