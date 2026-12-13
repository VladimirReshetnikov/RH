import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldTrial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldCharacterization

/-! The field input at a generator is equivalent to tests on original entries and one sample per pair. No label search, rank premise, or separately supplied cofactor is needed. -/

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
open TerminalTraceGram (Data)
open TerminalLatticeSample (fieldInput)
open RationalSupMetric (denominatorOf)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSource (integers)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

def Trials (Ω : Set (Fm PTm 1)) (P m : PTm 1) :=
  ∀ G H : PTm 1, occurs G m Ω → occurs H m Ω → checks P m G H zero ∈ Ω

theorem domain_iff_trials (g : Generated M x) (P m : PTm 1) (hm : le one m ∈ theory M x) :
    domain (rows (normalized P m) m) m ∈ theory M x ↔ Trials (theory M x) P m := by
  constructor
  · exact fun hd _ _ hg hh => check_of_domain g hm hd hg hh hm
  · intro h
    exact domain_of_coefficients g _ _ fun G H _ _ hg hh =>
      product_of_check g hm hm (h G H hg hh)

theorem field_iff_trials (g : Generated M x) (a : Data 1) (L r : PTm 1) :
    fieldInput a L r ∈ theory M x ↔
      le one a.degree ∈ theory M x ∧
      (∀ i : PTm 1, lt i a.degree ∈ theory M x →
        (denominatorOf (entry a.generator i) ≐ one) ∈ theory M x) ∧
      (embed (entry a.generator (pred a.degree)) ≐ qzero) ∉ theory M x ∧
      Trials (theory M x) a.generator a.degree := by
  constructor
  · intro h
    refine ⟨h.1,?_,h.2.2.2,(domain_iff_trials g a.generator a.degree h.1).mp h.2.2.1⟩
    have e : integers a.generator a.degree ∈ theory M x := h.2.1
    rw [integers,all_iff g] at e
    intro i
    specialize e i
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,denominatorOf,PTm.subst_succ,subst_sndT,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,one,PTm.subst_zero] at e
    exact e
  · rintro ⟨hm,integral,constant,h⟩
    exact field_of_coefficients g a L r hm integral constant fun G H _ _ hg hh =>
      product_of_check g hm hm (h G H hg hh)

#print axioms domain_iff_trials
#print axioms field_iff_trials

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
