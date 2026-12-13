import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCofinalRates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrime

/-! A sufficient condition for iPRA derivability using the computed cyclotomic prime. No choice of a witness uniform in the model or the input is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open NearRowsCofinal (cutoffCoordinate)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalModelNumerals (Generated)
open TerminalLatticeSample (OrbitSample identifies)
open TerminalRateAccount (ready Tests)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

variable {Γ : List (Fm PTm 1)}

def atFieldPrime (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)
    (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ (p : OrbitSample s t) (C X word h k I : PTm 1),
    le h (two*k) ∈ Ω ∧ identifies p C Ω ∧ (ready p C X).tracks word X ∈ Ω ∧
    ∃ u : Tests s t Ω (ready p C X) (fieldPrime s t) h k, u.affordable I ∈ Ω

def querySamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    atFieldPrime r.movingInputs (movingOrder r.tailOrder) (theory M x)

theorem rates_of_query (y : PTm 1) (h : querySamples y) : cofinalRates y := by
  intro M x gen dom _
  obtain ⟨p,C,X,word,a,k,I,ratio,conj,minor,u,pay⟩ := h M x gen dom
  exact ⟨⟨p,C,X,word,fieldPrime ((ordinary y).actual cutoff y).movingInputs
    (movingOrder ((ordinary y).actual cutoff y).tailOrder),a,k,I,dom.fieldWindow y p.M,ratio,conj,minor,u,pay⟩⟩

theorem rh_of_query_samples (first : querySamples cutoff) (second : querySamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_cofinal_rates (rates_of_query _ first) (rates_of_query _ second)

#print axioms rates_of_query
#print axioms rh_of_query_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
