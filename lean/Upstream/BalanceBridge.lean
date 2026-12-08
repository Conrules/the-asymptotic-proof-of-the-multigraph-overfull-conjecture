import StiebitzOverfull.RegularBalancing
import StiebitzOverfull.AxiomAudit
import Upstream.CFSMultigraphBridge
import Overfull.V64Balance

/-! Preserve the signed and unsigned coverage data when transporting the
compiled balancing lemma to partial colourings of labelled edge copies. -/

namespace Stiebitz

open Finset
open scoped BigOperators Classical
open BalancePartition

private theorem coverCount_of_local {V E : Type} [Fintype V] [DecidableEq V]
    {G : Multigraph V E} {A : Finset E} {q : ℕ}
    (C : G.ColouringOn A q) (i : Fin q) (S : Finset V) (P : V → Prop)
    (hp : ∀ v, P v ↔ v ∈ S) :
    (G.onEdges A).toCFS.coverCount C.colour i P = C.coveredCount i S := by
  unfold Overfull.V64.Multigraph.coverCount Multigraph.ColouringOn.coveredCount
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter, mem_univ, true_and, Multigraph.ColouringOn.mem_coloursAt,
    Multigraph.toCFS_incident, Multigraph.onEdges_incides, hp v]

private theorem proper_toCFS_of_local {V E : Type} {G : Multigraph V E} {A : Finset E} {q : ℕ}
    (C : G.ColouringOn A q) : (G.onEdges A).toCFS.Proper C.colour := by
  intro v e f he hf hc
  by_contra hne
  exact C.proper hne ⟨v, ((G.onEdges A).toCFS_incident v e).mp he,
    ((G.onEdges A).toCFS_incident v f).mp hf⟩ hc

/-- The verified multigraph balancing theorem, transported exactly to the
partially coloured graphs used in the manuscript. -/
theorem colourClassBalancing_theorem : ColourClassBalancing := by
  intro V E _ _ G A q p h C part d hs hsp hpp hcon hmean
  let J := (G.onEdges A).toCFS
  have signed (D : G.ColouringOn A q) (i : Fin p) (a : Fin q) :
      J.coverCount D.colour a (fun v => ∃ s, part v = some (.inl (i, s))) =
        D.coveredCount a (signedBlock part i) :=
    coverCount_of_local D a _ _ (by simp [signedBlock])
  have plain (D : G.ColouringOn A q) (i : Fin h) (a : Fin q) :
      J.coverCount D.colour a (fun v => part v = some (.inr i)) =
        D.coveredCount a (plainBlock part i) :=
    coverCount_of_local D a _ _ (by simp [plainBlock])
  have side (D : G.ColouringOn A q) (i : Fin p) (a : Fin q) (s : Bool) :
      J.coverCount D.colour a (fun v => part v = some (.inl (i, s))) =
        D.coveredCount a (signedSide part i s) :=
    coverCount_of_local D a _ _ (by simp [signedSide])
  have covered (D : G.ColouringOn A q) (v : V) (a : Fin q) :
      (∃ e, J.Incident v e ∧ D.colour e = a) ↔ a ∈ D.coloursAt v := by
    simp only [J, Multigraph.toCFS_incident, Multigraph.onEdges_incides,
      Multigraph.ColouringOn.mem_coloursAt]
  obtain ⟨c, hc, hs', hsp', hpp', hcon', hspread⟩ :=
    Overfull.V64.balance_color_classes J C.colour (proper_toCFS_of_local C) part
      (fun v hv a => (covered C v a).mpr (hs v hv a))
      (by intro i a b; simpa only [signed C] using hsp i a b)
      (by intro i a b; simpa only [plain C] using hpp i a b)
      d
      (by intro i a; simpa only [side C] using hcon i a)
      (by intro i; simpa only [side C] using hmean i)
  let D : G.ColouringOn A q := ⟨c, (G.onEdges A).proper_of_toCFS hc⟩
  refine ⟨D, fun v hv a => (covered D v a).mp (hs' v hv a), ?_, ?_, ?_, hspread⟩
  · intro i a
    have h := hsp' i a
    change J.coverCount D.colour a _ % 2 = _ at h
    simpa only [signed C, signed D] using h
  · intro i a
    have h := hpp' i a
    change J.coverCount D.colour a _ % 2 = _ at h
    simpa only [plain C, plain D] using h
  · intro i a
    have h := hcon' i a
    change (J.coverCount D.colour a _ : ℤ) - J.coverCount D.colour a _ = d i at h
    simpa only [side D] using h

#audit_mathlib_axioms colourClassBalancing_theorem

end Stiebitz
