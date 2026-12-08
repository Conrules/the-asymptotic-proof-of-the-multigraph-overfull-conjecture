import StiebitzOverfull.SharpnessExpansion

/-! An explicit q+1-colouring, transported through the odd blocks. -/

namespace Stiebitz.OddExpansion

variable {V E : Type} {B : Multigraph V E} (D : OddExpansion B)

def liftColor {r : ℕ} (c : E → Fin r) : D.Copy → Fin r
  | .inl e => c e
  | .inr ⟨v, e⟩ => c ((D.route v).symm (OddClique.slot e)).val

theorem liftColor_proper {r : ℕ} {c : E → Fin r} (hc : B.ProperColoring c) :
    D.graph.ProperColoring (D.liftColor c) := by
  intro f g hne hadj hcolor
  obtain ⟨⟨v,x⟩, hf, hg⟩ := hadj
  have hsame (a b : {e : E // B.Incides v e}) (hab : c a.val = c b.val) : a = b := by
    apply Subtype.ext
    by_contra hn
    exact hc hn ⟨v, a.property, b.property⟩ hab
  have extInt (e : E) (j : OddClique.Copy (D.size v) (D.layers v))
      (he : D.graph.Incides (D.vertex v x) (Sum.inl e))
      (hj : D.graph.Incides (D.vertex v x) (Sum.inr ⟨v,j⟩))
      (hcol : c e = c ((D.route v).symm (OddClique.slot j)).val) : False := by
    obtain ⟨hv, hm⟩ := (D.incides_external v x e).mp he
    have heq := hsame ⟨e,hv⟩ ((D.route v).symm (OddClique.slot j)) hcol
    have hm' := congrArg (fun e => (D.route v e).1) heq
    rw [(D.route v).apply_symm_apply] at hm'
    have hz : OddClique.slot j = (x, (OddClique.slot j).2) :=
      Prod.ext (hm'.symm.trans hm) rfl
    exact OddClique.not_incides_omitted (D.odd v) hz ((D.incides_internal v x j).mp hj)
  rcases f with e | ⟨a,i⟩ <;> rcases g with f | ⟨b,j⟩
  · obtain ⟨he, _⟩ := (D.incides_external v x e).mp hf
    obtain ⟨hf', _⟩ := (D.incides_external v x f).mp hg
    exact hne (congrArg Sum.inl (congrArg Subtype.val (hsame ⟨e,he⟩ ⟨f,hf'⟩ hcolor)))
  · have hb := D.incides_internal_index hg
    subst b
    exact extInt e j hf hg hcolor
  · have ha := D.incides_internal_index hf
    subst a
    exact extInt f i hg hf hcolor.symm
  · have ha := D.incides_internal_index hf
    have hb := D.incides_internal_index hg
    subst a
    subst b
    have hslot : OddClique.slot i = OddClique.slot j :=
      (D.route v).symm.injective (hsame _ _ hcolor)
    let z := OddClique.slot i
    have hi := (D.incides_internal v x i).mp hf
    have hj := (D.incides_internal v x j).mp hg
    have hxz : x ≠ z.1 := by
      intro hx
      exact OddClique.not_incides_omitted (D.odd v)
        (show OddClique.slot i = (z.1,z.2) from rfl) (hx ▸ hi)
    obtain ⟨k, _, hu⟩ := OddClique.existsUnique_incides_slot (D.odd v) x z.1 z.2 hxz
    have hi' := hu i ⟨hi, rfl⟩
    have hj' := hu j ⟨hj, hslot.symm⟩
    exact hne (congrArg (fun a => (Sum.inr (Sigma.mk v a) : D.Copy)) (hi'.trans hj'.symm))

/-- A colouring of the base extends to its odd complete expansion. -/
theorem edgeColorable_of_base {r : ℕ} (h : B.EdgeColorable r) : D.graph.EdgeColorable r := by
  obtain ⟨c, hc⟩ := h
  exact ⟨D.liftColor c, D.liftColor_proper hc⟩

end Stiebitz.OddExpansion

namespace Stiebitz.Petersen

private def cycleColor (p : Position) : Fin 3 :=
  ![0, 1, 0, 1, 2, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0] p

private theorem cycleColor_adj : ∀ (p p' : Position) (v : Vertex),
    Cycle p → Cycle p' → p ≠ p' → Incides v p → Incides v p' →
    cycleColor p ≠ cycleColor p' := by decide

private theorem spokes_disjoint : ∀ (p p' : Position) (v : Vertex),
    ¬ Cycle p → ¬ Cycle p' → Incides v p → Incides v p' → p = p' := by decide

def colorPlusOne (k : ℕ) (e : Copy k) : Fin (k + 4) :=
  if h : Cycle e.1 then
    ⟨k + 1 + (cycleColor e.1).val, by have := (cycleColor e.1).isLt; omega⟩
  else ⟨e.2.val, by
    have hw : weight k e.1 = k + 1 := if_neg h
    have hlt : e.2.val < k + 1 := hw ▸ e.2.isLt
    omega⟩

theorem weighted_edgeColorable_plus_one (k : ℕ) : (weighted k).EdgeColorable (k + 4) := by
  refine ⟨colorPlusOne k, ?_⟩
  intro e f hne hadj hcol
  obtain ⟨v, hev, hfv⟩ := hadj
  change Incides v e.1 at hev
  change Incides v f.1 at hfv
  have hv := congrArg Fin.val hcol
  rcases e with ⟨p,a⟩
  rcases f with ⟨p',b⟩
  change Incides v p at hev
  change Incides v p' at hfv
  by_cases he : Cycle p <;> by_cases hf : Cycle p'
  · have hp : p ≠ p' := by
      intro h
      subst p'
      have hw : weight k p = 1 := if_pos he
      have ha : a.val < 1 := hw ▸ a.isLt
      have hb : b.val < 1 := hw ▸ b.isLt
      exact hne (congrArg (Sigma.mk p) (Fin.ext (by omega)))
    have hcc := cycleColor_adj p p' v he hf hp hev hfv
    simp [colorPlusOne, he, hf] at hv
    exact hcc (Fin.ext hv)
  · have hw : weight k p' = k+1 := if_neg hf
    have hb : b.val < k+1 := hw ▸ b.isLt
    simp [colorPlusOne, he, hf] at hv
    omega
  · have hw : weight k p = k+1 := if_neg he
    have ha : a.val < k+1 := hw ▸ a.isLt
    simp [colorPlusOne, he, hf] at hv
    omega
  · have hp := spokes_disjoint p p' v he hf hev hfv
    subst p'
    simp [colorPlusOne, he] at hv
    exact hne (congrArg (Sigma.mk p) (Fin.ext hv))

end Stiebitz.Petersen

