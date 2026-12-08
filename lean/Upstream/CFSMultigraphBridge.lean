import StiebitzOverfull.Relabel
import StiebitzOverfull.RegularThreshold
import Overfull.V64Multigraph

/-! A checked model bridge to the ordered-endpoint multigraphs used by the
    Chen–Folz–Shan v69 formalization. -/

open Finset

namespace Stiebitz.Multigraph

variable {V E : Type} (G : Multigraph V E)

def toCFS : Overfull.V64.Multigraph V E where
  ends e := (G.tail e, G.head e)
  loopless := G.loopless

@[simp] theorem toCFS_incident (v : V) (e : E) : G.toCFS.Incident v e ↔ G.Incides v e := by
  unfold Overfull.V64.Multigraph.Incident Incides toCFS
  exact or_congr eq_comm eq_comm

theorem proper_of_toCFS {q : ℕ} {c : E → Fin q} (hc : G.toCFS.Proper c) : G.ProperColoring c := by
  intro e f hne hadj heq
  obtain ⟨v, he, hf⟩ := hadj
  exact hne (hc ((G.toCFS_incident v e).mpr he) ((G.toCFS_incident v f).mpr hf) heq)

theorem toCFS_oneFactorization {q : ℕ} (h : G.toCFS.OneFactorization q) : G.OneFactorization q := by
  obtain ⟨C, hC, hs⟩ := h
  refine ⟨C, G.proper_of_toCFS hC, fun v i => ?_⟩
  obtain ⟨e, he, hei⟩ := hs v i
  exact ⟨e, (G.toCFS_incident v e).mp he, hei⟩

variable [DecidableEq V] [Fintype E]

theorem toCFS_degree (v : V) : G.toCFS.degree v = G.degree v := by
  unfold Overfull.V64.Multigraph.degree degree
  congr 1
  ext e
  simp only [Overfull.V64.Multigraph.mem_incidentEdges, G.mem_incidentEdges, G.toCFS_incident]

theorem toCFS_multiplicity (u v : V) : G.toCFS.multiplicity u v = G.multiplicity u v := by
  classical
  unfold Overfull.V64.Multigraph.multiplicity multiplicity
  congr 1
  ext e
  rw [Overfull.V64.Multigraph.parallelEdges, Finset.mem_filter, G.mem_edgesBetween]
  simp only [Finset.mem_univ, true_and, Overfull.V64.Multigraph.Joins, HasEndpoints, toCFS, Prod.mk.injEq]

theorem toCFS_insideEdges (A : Finset V) : G.toCFS.inducedEdges A = G.insideEdges A := by
  ext e
  simp only [Overfull.V64.Multigraph.mem_inducedEdges, G.mem_insideEdges, toCFS]

theorem toCFS_oddCapacity {q : ℕ} (h : G.OddCapacity q) : G.toCFS.NoOverfull q := by
  intro S hS
  rw [Overfull.V64.Multigraph.inducedEdgeCount, G.toCFS_insideEdges]
  exact h S hS

end Stiebitz.Multigraph

namespace Stiebitz

/-- The exact regular statement from `Overfull/V64Main.lean`, expressed using
    only the upstream multigraph model so the bridge can be verified independently. -/
def CFSRegularCharacterization : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m D : ℕ), 0 < r → n₀ ≤ n →
    ∀ G : Overfull.V64.Multigraph (Fin n) (Fin m), G.MultiplicityLE r → G.Regular D →
      r * (2 * (n / 10) - 1) < D → (G.OneFactorization D ↔ G.NoOverfull D)

theorem regularIntegerCutoff_from_cfs (cfs : CFSRegularCharacterization) : RegularIntegerCutoff := by
  classical
  obtain ⟨n₀, _, hcfs⟩ := cfs
  refine ⟨n₀, ?_⟩
  intro V E _ _ _ R q μ hN hμ hmult hreg hcap hcutoff
  let f := Fintype.equivFin V
  let g := Fintype.equivFin E
  let H := R.relabel f g
  have hmult' : H.toCFS.MultiplicityLE μ := by
    intro u v
    obtain ⟨x, rfl⟩ := f.surjective u
    obtain ⟨y, rfl⟩ := f.surjective v
    rw [H.toCFS_multiplicity, R.relabel_multiplicity]
    exact (R.multiplicity_le_maxMultiplicity _ _).trans hmult
  have hreg' : H.toCFS.Regular q := by
    intro u
    obtain ⟨v, rfl⟩ := f.surjective u
    rw [H.toCFS_degree, R.relabel_degree]
    exact hreg v
  have hdeg : R.maxDegree ≤ q := (R.maxDegree_le_iff q).mpr fun v => (hreg v).le
  have hno : R.OddCapacity q := (R.noOverfull_iff_oddCapacity hdeg).mp hcap
  have hno' := H.toCFS_oddCapacity (R.relabel_oddCapacity f g hno)
  have hfactor := (hcfs μ (Fintype.card V) (Fintype.card E) q hμ hN
    H.toCFS hmult' hreg' hcutoff).mpr hno'
  exact R.factorization_of_relabel f g (H.toCFS_oneFactorization hfactor)

end Stiebitz
