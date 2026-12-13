import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldMinimal

/-! Field input at a generated point from the monic equation and absence of lower-degree relations in a Cauchy sample. -/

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

variable {M : PRAModel} {x : M.V}

theorem field_of_separated (g : Generated M x) (a : Data 1) (L r : PTm 1)
    (hm : le one a.degree ∈ theory M x)
    (integral : ∀ i : PTm 1, lt i a.degree ∈ theory M x →
      (denominatorOf (entry a.generator i) ≐ one) ∈ theory M x)
    (constant : (embed (entry a.generator (pred a.degree)) ≐ qzero) ∉ theory M x)
    {R : PTm 1} {z : PTm 1 → PTm 1}
    (root : Root (theory M x) a.generator a.degree R z)
    (h : Separated (theory M x) a.degree z) :
    fieldInput a L r ∈ theory M x :=
  field_of_coefficients g a L r hm integral constant fun _ _ _ _ => products g hm root h

theorem field_of_minimal (g : Generated M x) (a : Data 1) (L r : PTm 1)
    (hm : le one a.degree ∈ theory M x)
    (integral : ∀ i : PTm 1, lt i a.degree ∈ theory M x →
      (denominatorOf (entry a.generator i) ≐ one) ∈ theory M x)
    (constant : (embed (entry a.generator (pred a.degree)) ≐ qzero) ∉ theory M x)
    {R : PTm 1} {z : PTm 1 → PTm 1}
    (root : Root (theory M x) a.generator a.degree R z)
    (c : Cauchy (theory M x) z) (h : Minimal (theory M x) a.degree z) :
    fieldInput a L r ∈ theory M x :=
  field_of_separated g a L r hm integral constant root (separated_of_minimal root c h)

#print axioms field_of_separated
#print axioms field_of_minimal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
