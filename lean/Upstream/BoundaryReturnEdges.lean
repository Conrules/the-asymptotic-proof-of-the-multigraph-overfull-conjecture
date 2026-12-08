import Upstream.BoundaryCircuitColouring
import Upstream.CFSMultigraphBridge
import Overfull.V64BoundaryCompletionReturnEdges

/-! Return all temporarily removed copies after colouring the circuits.
Greedy insertion and preservation of label parities use the actual
endpoint sets and the exact palette of selected colours. -/

open Finset
open scoped Classical

namespace Stiebitz.Multigraph

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Multigraph V E) {q : ℕ}

omit [Fintype E] in
private theorem toCFS_partial_cover (X : Finset E) (c : E → Fin q) (C : G.ColouringOn X q)
    (agree : ∀ e : ↥X, c e = C.colour e) (T : Finset V) (i : Fin q) :
    G.toCFS.coveredIn X c i T = T.filter (fun v => i ∈ C.coloursAt v) := by
  ext v
  rw [G.toCFS.mem_coveredIn, Finset.mem_filter]
  simp only [G.toCFS_incident, C.mem_coloursAt]
  constructor
  · rintro ⟨hv, e, he, inc, colour⟩
    exact ⟨hv, ⟨e, he⟩, inc, (agree ⟨e, he⟩).symm.trans colour⟩
  · rintro ⟨hv, e, inc, colour⟩
    exact ⟨hv, e, e.property, inc, (agree e).trans colour⟩

/-- Finish the crossing-edge recolouring by returning the three omitted
sets in the manuscript's order. The original crossing assignments and
their parities on the combined labels survive. Any vertex with full degree
in the resulting boundary is covered by every colour. -/
theorem boundary_return_omitted_copies (label : V → L) (qpos : 0 < q)
    (X I₁ I₂ I₃ : Finset E) (disjoint : Disjoint X I₁)
    (C : G.ColouringOn X q) (Sel : Finset (Fin q)) (d s : ℕ) {a : ℝ}
    (ha : 0 ≤ a)
    (selectedDegree : ∀ w, ((X.filter (fun e => ∃ he : e ∈ X, C.colour ⟨e, he⟩ ∈ Sel)).filter
      (G.Incides w)).card ≤ d)
    (internalDegree : ∀ e ∈ I₁, ∀ w, G.Incides w e →
      ((I₁.filter (G.Incides w)).card : ℝ) ≤ 41 * a * q)
    (enough : s ≤ Sel.card) (reserve : 2 * (d : ℝ) + 82 * a * q < s)
    (privateEnds : ∀ e ∈ I₂, ∃ u x, G.HasEndpoints u x e ∧ G.degree u ≤ q ∧ G.degree x ≤ 1)
    (lowDegree : ∀ e ∈ I₃, ∀ w, G.Incides w e → (G.degree w : ℝ) ≤ a * q)
    (small : 2 * a * q < q)
    (inner : ∀ e ∈ I₁ ∪ I₂ ∪ I₃, label (G.tail e) = label (G.head e)) :
    let all := ((X ∪ I₁) ∪ I₂) ∪ I₃
    ∃ D : G.ColouringOn all q,
      (∀ e : ↥X, ∀ h : (e : E) ∈ all, D.colour ⟨e, h⟩ = C.colour e) ∧
      (∀ i l, (((univ.filter (fun v => label v = l)).filter (fun v => i ∈ D.coloursAt v)).card % 2) =
        (((univ.filter (fun v => label v = l)).filter (fun v => i ∈ C.coloursAt v)).card % 2)) ∧
      ∀ v, (G.onEdges all).degree v = q → ∀ i, i ∈ D.coloursAt v := by
  let H := G.toCFS
  let c (e : E) : Fin q := if he : e ∈ X then C.colour ⟨e, he⟩ else ⟨0, qpos⟩
  have hc (e : ↥X) : c e = C.colour e := dif_pos e.property
  have hp : H.ProperOn X c := by
    intro v e f he hf hev hfv hcolour
    have hi : (⟨e, he⟩ : ↥X) = ⟨f, hf⟩ := by
      by_contra hn
      refine C.proper hn ⟨v, (G.toCFS_incident v e).mp hev, (G.toCFS_incident v f).mp hfv⟩ ?_
      exact (hc ⟨e, he⟩).symm.trans (hcolour.trans (hc ⟨f, hf⟩))
    exact congrArg Subtype.val hi
  have hSel (w : V) : ((X.filter fun e => c e ∈ Sel).filter (H.Incident w)).card ≤ d := by
    convert selectedDegree w using 1
    congr 1
    ext e
    simp only [mem_filter, H, G.toCFS_incident]
    exact ⟨fun ⟨⟨he, hce⟩, hwe⟩ => ⟨⟨he, he, (hc ⟨e, he⟩) ▸ hce⟩, hwe⟩,
      fun ⟨⟨he, h, hce⟩, hwe⟩ => ⟨⟨he, (hc ⟨e, h⟩).symm ▸ hce⟩, hwe⟩⟩
  obtain ⟨c₁, h₁, keep₁, _⟩ := H.return_internal_selected X I₁ disjoint c hp Sel d s ha
      hSel (by simpa only [H, G.toCFS_incident] using internalDegree) enough reserve
  have hPrivate : ∀ e ∈ I₂, ∃ u x, H.Joins u x e ∧ H.degree u ≤ q ∧ H.degree x ≤ 1 := by
    intro e he
    obtain ⟨u, x, ends, hu, hx⟩ := privateEnds e he
    have hj : H.Joins u x e := by
      simpa [H, toCFS, HasEndpoints, Overfull.V64.Multigraph.Joins] using ends
    exact ⟨u, x, hj, (G.toCFS_degree u).trans_le hu, (G.toCFS_degree x).trans_le hx⟩
  obtain ⟨c₂, h₂, keep₂⟩ := H.return_private_ends (X ∪ I₁) I₂ c₁ h₁ hPrivate
  obtain ⟨c₃, h₃, keep₃⟩ := H.return_combined ((X ∪ I₁) ∪ I₂) I₃ c₂ h₂
      (by simpa only [H, G.toCFS_incident, G.toCFS_degree] using lowDegree) small
  let all := ((X ∪ I₁) ∪ I₂) ∪ I₃
  let D : G.ColouringOn all q := ⟨fun e => c₃ e, by
    intro e f hne hj hcol
    obtain ⟨v, he, hf⟩ := hj
    exact hne (Subtype.ext (h₃ e.property f.property
      ((G.toCFS_incident v e).mpr he) ((G.toCFS_incident v f).mpr hf) hcol))⟩
  have keep (e : E) (he : e ∈ X) : c₃ e = c e := by
    rw [keep₃ _ (mem_union_left _ (mem_union_left _ he)), keep₂ _ (mem_union_left _ he), keep₁ _ he]
  have hX : X ⊆ all := fun _ he => mem_union_left _ (mem_union_left _ (mem_union_left _ he))
  refine ⟨D, fun e _ => (keep e e.property).trans (hc e), ?_, ?_⟩
  · intro i l
    let T := univ.filter (fun v => label v = l)
    have h := H.extension_parity hX c c₃ keep h₃ i T (by
      intro e he hins
      have hI : e ∈ I₁ ∪ I₂ ∪ I₃ := by
        have hx := (mem_sdiff.mp he).2
        have hm := (mem_sdiff.mp he).1
        simp only [all, mem_union] at hm ⊢
        tauto
      have hEq := inner e hI
      change G.tail e ∈ T ∨ G.head e ∈ T at hins
      change G.tail e ∈ T ∧ G.head e ∈ T
      simp only [T, Finset.mem_filter, mem_univ, true_and] at hins ⊢
      rw [hEq] at hins ⊢
      simpa using hins)
    rw [G.toCFS_partial_cover all c₃ D (fun _ => rfl),
      G.toCFS_partial_cover X c C hc] at h
    exact h
  · intro v h i
    have hcard := (D.card_coloursAt v).trans h
    rw [Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin q).symm)]
    exact mem_univ i

#audit_mathlib_axioms boundary_return_omitted_copies

end Stiebitz.Multigraph
