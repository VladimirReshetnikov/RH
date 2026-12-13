import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldBezout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldSampler

/-! Coefficient-wise Bézout identities suffice without a prior choice of Cauchy branch. Use the first entry of each computed root list at its own scale. -/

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
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

theorem domain_of_coprime (g : Generated M x) {P m : PTm 1}
    (hm : le one m ∈ theory M x) (h : Coprime (theory M x) P m) :
    domain (rows (normalized P m) m) m ∈ theory M x := by
  have root := first_root P m hm
  exact domain_of_coefficients g _ _ fun _ _ _ _ =>
    products g hm root (separated_of_coprime root h)

theorem field_of_coprime (g : Generated M x) (a : Data 1) (L r : PTm 1)
    (hm : le one a.degree ∈ theory M x)
    (integral : ∀ i : PTm 1, lt i a.degree ∈ theory M x →
      (denominatorOf (entry a.generator i) ≐ one) ∈ theory M x)
    (constant : (embed (entry a.generator (pred a.degree)) ≐ qzero) ∉ theory M x)
    (h : Coprime (theory M x) a.generator a.degree) :
    fieldInput a L r ∈ theory M x :=
  field_of_separated g a L r hm integral constant (first_root _ _ hm)
    (separated_of_coprime (first_root _ _ hm) h)

#print axioms domain_of_coprime
#print axioms field_of_coprime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
