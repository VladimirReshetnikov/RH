import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryVolume

/-! A sufficient condition for derivability of ordinary RH with the local balance split into four geometric estimates. Each pointed model can use its own witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 1590000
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

def volumeSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    let Ω := theory M x
    ∃ (p : OrbitSample s t) (C X word h k : PTm 1),
      le h (two*k) ∈ Ω ∧ identifies p C Ω ∧ (ready p C X).tracks word X ∈ Ω ∧
      ∃ u : Tests s t Ω (ready p C X) (fieldPrime s t) h k, volumeCheck u ∈ Ω

theorem chain_samples_of_volume (y : PTm 1) (h : volumeSamples y) : chainSamples y := by
  intro M x gen dom
  let r := (ordinary y).actual cutoff y
  obtain ⟨p,C,X,word,a,k,ratio,conj,minor,u,pay⟩ := h M x gen dom
  exact ⟨p,C,X,word,a,k,ratio,conj,minor,u,
    chain_of_volume r r.tailOrder (le_add_left _ _) (dom.ordinary_supply y) u pay⟩

theorem rh_of_volume_samples (first : volumeSamples cutoff) (second : volumeSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_chain_samples (chain_samples_of_volume _ first) (chain_samples_of_volume _ second)

#print axioms chain_samples_of_volume
#print axioms rh_of_volume_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
