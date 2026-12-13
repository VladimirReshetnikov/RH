import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldCharacterization

/-! For each nonzero shorter polynomial, one precision excludes a common approximate zero anywhere in the disk. The explicit choice is the cofactor demand plus one more than the inverse margin. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalEulerQuotient (original)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSource (radius)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

def common (Ω : Set (Fm PTm 1)) (P m A R D z : PTm 1) :=
  bounded z R one ∈ Ω ∧ bounded (evaluate (original P m) z) one D ∈ Ω ∧
    bounded (atPoint A m z) one D ∈ Ω

def cutoff (P m A R : PTm 1) := required P m A R + succ (margin P m A R)

theorem explicit_gap (g : Generated M x) {P m A : PTm 1} (R z : PTm 1)
    (hm : le one m ∈ theory M x)
    (hd : domain (rows (normalized P m) m) m ∈ theory M x)
    (ha : nontrivial A m (theory M x)) :
    ¬ common (theory M x) P m A R (cutoff P m A R) z := by
  rintro ⟨hz,hf,b⟩
  let D := required P m A R
  let E := cutoff P m A R
  have h : le one D ∈ theory M x := demand_positive _ _
  have a : bounded (evaluate (original P m) z) one D ∈ theory M x :=
    close (maximal M x) (Γ := [le one D,bounded (evaluate (original P m) z) one E])
      (by simp [Uses,h,E,hf]) (bounded_radius_mono_den Prf.hyp0 (le_add_right _ _) Prf.hyp1)
  have gap : lt (margin P m A R) E ∈ theory M x :=
    close (maximal M x) (Γ := []) (by simp [Uses]) (le_add_left _ _)
  exact incompatible (demand_positive _ _) gap (floor_of_domain g hm hd ha hz a) b

def Gap (Ω : Set (Fm PTm 1)) (P m R : PTm 1) :=
  ∀ A : PTm 1, nontrivial A m Ω → ∃ D : PTm 1, le one D ∈ Ω ∧
    ∀ z : PTm 1, ¬ common Ω P m A R D z

theorem gap_of_domain (g : Generated M x) {P m : PTm 1} (R : PTm 1) (hm : le one m ∈ theory M x)
    (hd : domain (rows (normalized P m) m) m ∈ theory M x) : Gap (theory M x) P m R := by
  intro A ha
  exact ⟨cutoff P m A R,close (maximal M x) (Γ := []) (by simp [Uses])
    (le_trans (Common.one_le_succ _) (le_add_left _ _)),fun z => explicit_gap g R z hm hd ha⟩

theorem domain_iff_gap (g : Generated M x) (P m : PTm 1) (hm : le one m ∈ theory M x) :
    domain (rows (normalized P m) m) m ∈ theory M x ↔ Gap (theory M x) P m (radius P m) := by
  refine ⟨gap_of_domain g _ hm,?_⟩
  intro h
  apply (domain_iff_first g P m hm).mpr
  intro A ha
  obtain ⟨D,hd,no⟩ := h A ha
  obtain ⟨u,hu⟩ := first_root P m hm D hd
  refine ⟨D,hd,u,?_⟩
  intro v hv
  obtain ⟨hz,hf⟩ := hu v hv
  exact not_small fun b => no _ ⟨hz,hf,b⟩

#print axioms explicit_gap
#print axioms gap_of_domain
#print axioms domain_iff_gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
