import StiebitzOverfull.BoundaryRestriction
import StiebitzOverfull.Palette
import Mathlib.Data.Fintype.EquivFin

namespace Stiebitz.Multigraph

open Finset
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Multigraph V E)

/-- Pendant edges on the prescribed old copies, with leaf counts based on
the full graph. There is exactly one new edge for each leaf vertex. -/
def withPrivateLeavesOn (q : ℕ) (O : Finset V) (s : Finset E) :
    Multigraph (V ⊕ G.PrivateLeaves q O) (↥s ⊕ G.PrivateLeaves q O) where
  tail
    | .inl e => .inl (G.tail e)
    | .inr w => .inl w.1
  head
    | .inl e => .inl (G.head e)
    | .inr w => .inr w
  loopless
    | .inl e => fun h => G.loopless e (Sum.inl.inj h)
    | .inr _ => Sum.inl_ne_inr

theorem withPrivateLeavesOn_degree_old (q : ℕ) (O : Finset V) (s : Finset E) (v : V) :
    (G.withPrivateLeavesOn q O s).degree (Sum.inl v) =
      (G.onEdges s).degree v + if v ∈ O then q - G.degree v else 0 := by
  have hsplit : (G.withPrivateLeavesOn q O s).degree (Sum.inl v) =
      (∑ e : ↥s, if G.Incides v e then 1 else 0) +
        (∑ w : G.PrivateLeaves q O, if w.1 = v then 1 else 0) := by
    change (univ.filter ((G.withPrivateLeavesOn q O s).Incides (Sum.inl v))).card = _
    rw [card_filter, Fintype.sum_sum_type]
    congr 1 <;> apply sum_congr rfl <;> intro e _ <;> simp [withPrivateLeavesOn, Incides]
    split_ifs with h <;> simp [h]
  rw [hsplit]
  have hbase : (G.onEdges s).degree v = ∑ e : ↥s, if G.Incides v e then 1 else 0 := by
    change (univ.filter ((G.onEdges s).Incides v)).card = _
    rw [card_filter]
    rfl
  rw [hbase]
  congr 1
  rw [Fintype.sum_sigma]
  have hs : (∑ a : V, ∑ _i : Fin (if a ∈ O then q - G.degree a else 0),
        if a = v then 1 else 0) = ∑ a : V, if a = v then (if a ∈ O then q - G.degree a else 0) else 0 := by
    apply sum_congr rfl
    intro a _
    by_cases h : a = v <;> simp [h]
  rw [hs]
  simp

omit [Fintype V] in
private theorem attach_incides {q : ℕ} {O : Finset V} {s : Finset E}
    {w : G.PrivateLeaves q O} {v : V ⊕ G.PrivateLeaves q O} :
    (G.withPrivateLeavesOn q O s).Incides v (.inr w) ↔ Sum.inl w.1 = v ∨ Sum.inr w = v := Iff.rfl

variable [DecidableEq E]

omit [Fintype V] in
/-- Colour each new leaf with a distinct colour missing at its old endpoint.
All previously assigned colours are retained. -/
theorem ColouringOn.exists_extend_privateLeaves {q : ℕ} {s : Finset E} (C : G.ColouringOn s q)
    (O : Finset V) :
    ∃ c : (↥s ⊕ G.PrivateLeaves q O) → Fin q, (G.withPrivateLeavesOn q O s).ProperColoring c ∧
      ∀ e : ↥s, c (.inl e) = C.colour e := by
  classical
  have havail (v : V) : Fintype.card (Fin (if v ∈ O then q - G.degree v else 0)) ≤
      Fintype.card (↥(C.coloursAt v)ᶜ) := by
    rw [Fintype.card_fin, Fintype.card_coe, C.card_unused]
    have hd := G.onEdges_degree_le s v
    split_ifs <;> omega
  let pick (v : V) : Fin (if v ∈ O then q - G.degree v else 0) ↪ ↥(C.coloursAt v)ᶜ :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (havail v))
  let newColour (w : G.PrivateLeaves q O) := ((pick w.1 w.2) : Fin q)
  have hoff (w : G.PrivateLeaves q O) : newColour w ∉ C.coloursAt w.1 :=
    mem_compl.mp (pick w.1 w.2).property
  have hinj (a b : G.PrivateLeaves q O) (hab : a.1 = b.1) (hcol : newColour a = newColour b) : a = b := by
    obtain ⟨u, i⟩ := a
    obtain ⟨v, j⟩ := b
    simp only at hab
    subst v
    have hidx : i = j := (pick u).injective (Subtype.ext hcol)
    subst j
    rfl
  let R := G.withPrivateLeavesOn q O s
  let c := Sum.elim C.colour newColour
  have hdiff (e : ↥s) (w : G.PrivateLeaves q O) (h : R.AdjacentEdges (.inl e) (.inr w)) :
      C.colour e ≠ newColour w := by
    obtain ⟨v, he, hw⟩ := h
    cases v with
    | inl v =>
      have hwv : w.1 = v := by simpa [R, G.attach_incides] using hw
      have hev : G.Incides v e := by simpa [R, Incides, withPrivateLeavesOn] using he
      intro hc
      apply hoff w
      rw [← hc, hwv]
      exact C.mem_coloursAt.mpr ⟨e, hev, rfl⟩
    | inr v => simp [R, Incides, withPrivateLeavesOn] at he
  refine ⟨c, ?_, fun _ => rfl⟩
  rintro (e | a) (f | b) hne hadj hcol
  · obtain ⟨w, he, hf⟩ := hadj
    cases w with
    | inl v =>
      apply C.proper (fun hef => hne (congrArg Sum.inl hef)) _ hcol
      exact ⟨v, by simpa [R, Incides, withPrivateLeavesOn] using he,
        by simpa [R, Incides, withPrivateLeavesOn] using hf⟩
    | inr v => simp [Incides, withPrivateLeavesOn] at he
  · exact hdiff e b hadj hcol
  · exact hdiff f a (R.adjacentEdges_comm.mp hadj) hcol.symm
  · obtain ⟨w, ha, hb⟩ := hadj
    apply hne
    congr 1
    cases w with
    | inl v =>
      have hav : a.1 = v := by simpa [R, G.attach_incides] using ha
      have hbv : b.1 = v := by simpa [R, G.attach_incides] using hb
      exact hinj a b (hav.trans hbv.symm) hcol
    | inr v =>
      have hav : a = v := by simpa [R, G.attach_incides] using ha
      have hbv : b = v := by simpa [R, G.attach_incides] using hb
      exact hav.trans hbv.symm

omit [Fintype V] in
private theorem onEdges_delete_degree (e : E) (v : V) :
    (G.onEdges (univ.erase e)).degree v = G.degree v - if G.Incides v e then 1 else 0 := by
  have heq : G.incidentEdges v ∩ univ.erase e = (G.incidentEdges v).erase e := by
    ext f; simp; tauto
  rw [G.onEdges_degree, heq]
  by_cases hv : G.Incides v e
  · rw [if_pos hv, card_erase_of_mem (G.mem_incidentEdges.mpr hv)]
    rfl
  · rw [if_neg hv, erase_eq_of_notMem (fun h => hv (G.mem_incidentEdges.mp h)), Nat.sub_zero]
    rfl

/-- Starting with a colouring after removing one old edge copy, the leaf
extension leaves precisely one missing colour at each saturated endpoint
of that copy, and none at other saturated vertices. -/
theorem ColouringOn.privateLeaves_delete_missing {q : ℕ} (e : E)
    (C : G.ColouringOn (univ.erase e) q) (O : Finset V) (hd : G.maxDegree ≤ q) :
    ∃ D : (G.withPrivateLeavesOn q O (univ.erase e)).ColouringOn univ q,
      (∀ f : ↥((univ : Finset E).erase e), D.colour ⟨Sum.inl f, mem_univ _⟩ = C.colour f) ∧
      ∀ v ∈ O, (D.coloursAt (Sum.inl v))ᶜ.card = if G.Incides v e then 1 else 0 := by
  obtain ⟨c, hc, hkeep⟩ := C.exists_extend_privateLeaves G O
  let R := G.withPrivateLeavesOn q O (univ.erase e)
  let D : R.ColouringOn univ q :=
    ⟨fun f => c f, (R.onEdgesEmbedding univ).properColoring hc⟩
  refine ⟨D, hkeep, ?_⟩
  intro v hv
  rw [D.card_unused, R.onEdges_degree, inter_univ]
  change q - (G.withPrivateLeavesOn q O (univ.erase e)).degree (Sum.inl v) = _
  rw [G.withPrivateLeavesOn_degree_old, G.onEdges_delete_degree, if_pos hv]
  have hq := (G.degree_le_maxDegree v).trans hd
  by_cases hi : G.Incides v e
  · have hdeg : 1 ≤ G.degree v := card_pos.mpr ⟨e, G.mem_incidentEdges.mpr hi⟩
    rw [if_pos hi]
    omega
  · rw [if_neg hi]
    omega

end Stiebitz.Multigraph
