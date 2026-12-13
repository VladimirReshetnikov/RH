import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldStability

/-! If a Cauchy root satisfies no nontrivial rational relation of lower degree, every such polynomial stays away from zero on a tail. Thus products remain nonzero modulo the monic input. -/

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
open GaussianRationalMetric (distanceBounded)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

def Cauchy (Ω : Set (Fm PTm 1)) (z : PTm 1 → PTm 1) :=
  ∀ D : PTm 1, le one D ∈ Ω → ∃ u : PTm 1, ∀ v w : PTm 1,
    le u v ∈ Ω → le u w ∈ Ω → distanceBounded (z v) (z w) one D ∈ Ω

def Vanishes (Ω : Set (Fm PTm 1)) (A m : PTm 1) (z : PTm 1 → PTm 1) :=
  ∀ D : PTm 1, le one D ∈ Ω → Eventually Ω (fun v => bounded (atPoint A m (z v)) one D ∈ Ω)

def Minimal (Ω : Set (Fm PTm 1)) (m : PTm 1) (z : PTm 1 → PTm 1) :=
  ∀ A : PTm 1, nontrivial A m Ω → ¬ Vanishes Ω A m z

theorem separated_of_minimal {P m R : PTm 1} {z : PTm 1 → PTm 1}
    (root : Root (theory M x) P m R z) (c : Cauchy (theory M x) z)
    (h : Minimal (theory M x) m z) : Separated (theory M x) m z := by
  intro A ha
  have miss := h A ha
  rw [Vanishes,not_forall] at miss
  obtain ⟨D,bad⟩ := miss
  obtain ⟨hd,ne⟩ := Classical.not_imp.mp bad
  obtain ⟨u,near⟩ := c _ (positive A m R D hd)
  have later : Eventually (theory M x) (fun v => le u v ∈ theory M x) := ⟨u,fun _ e => e⟩
  obtain ⟨v,tail⟩ := later.and (root D hd)
  have large : ∃ w, le v w ∈ theory M x ∧ bounded (atPoint A m (z w)) one D ∉ theory M x := by
    by_contra h
    exact ne ⟨v,fun w e => Classical.byContradiction fun f => h ⟨w,e,f⟩⟩
  obtain ⟨w,hw,gt⟩ := large
  refine ⟨two*D,close (maximal M x) (Γ := [le one D]) (by simp [Uses,hd])
    (Common.one_le_mul _ _ Common.one_le_two Prf.hyp0),v,?_⟩
  intro j hj
  have a := tail j hj
  have b := tail w hw
  exact stable A m R D _ _ hd a.2.1 b.2.1 (near j w a.1 b.1) gt

theorem domain_of_minimal (g : Generated M x) {P m R : PTm 1} {z : PTm 1 → PTm 1}
    (hm : le one m ∈ theory M x) (root : Root (theory M x) P m R z)
    (c : Cauchy (theory M x) z) (h : Minimal (theory M x) m z) :
    domain (rows (normalized P m) m) m ∈ theory M x :=
  domain_of_coefficients g _ _ fun _ _ _ _ => products g hm root (separated_of_minimal root c h)

#print axioms separated_of_minimal
#print axioms domain_of_minimal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
