import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCredit

/-! A sufficient condition for existence of an ordinary RH derivation with the schedule input and all three credits fixed. Only the witnesses at each pointed model need be chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item chainBalance budget chart Tests ready)
open TerminalLatticeSample (OrbitSample identifies)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalModelNumerals (Generated)
open RHEndpointUnit (cutoff)

variable {Γ : List (Fm PTm 1)}

def atChainPrice (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)
    (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ (p : OrbitSample s t) (C X word h k : PTm 1),
    le h (two*k) ∈ Ω ∧ identifies p C Ω ∧ (ready p C X).tracks word X ∈ Ω ∧
    ∃ u : Tests s t Ω (ready p C X) (fieldPrime s t) h k, chainCheck u ∈ Ω

def chainSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    atChainPrice r.movingInputs (movingOrder r.tailOrder) (theory M x)

theorem query_of_chain (y : PTm 1) (h : chainSamples y) : querySamples y := by
  intro M x gen dom
  let r := (ordinary y).actual cutoff y
  obtain ⟨p,C,X,word,a,k,ratio,conj,minor,u,pay⟩ := h M x gen dom
  exact ⟨p,C,X,word,a,k,fieldDiscriminant r.movingInputs,ratio,conj,minor,u,
    affordable_of_chain r r.tailOrder (le_add_left _ _) (dom.ordinary_supply y) u pay⟩

theorem rh_of_chain_samples (first : chainSamples cutoff) (second : chainSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_query_samples (query_of_chain _ first) (query_of_chain _ second)

#print axioms query_of_chain
#print axioms rh_of_chain_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
