import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScalarModels

/-! Calibrated samples give the required scalar estimate in each generated
model. The scalar criterion then supplies a uniform bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1340000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalLatticeSample (Calibrated)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated nonstandardSamples)

def cofinalSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Calibrated r.movingInputs (movingOrder r.tailOrder) (theory M x))

theorem eventual_of_cofinal (y : PTm 1) (h : cofinalSamples y) :
    ∃ k, eventualNear y k :=
  eventual_of_scalar_models y fun M x gen dom guard =>
    scalar_of_point y M x guard (h M x gen dom guard)

theorem rh_of_cofinal_samples (first : cofinalSamples cutoff)
    (second : cofinalSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_eventual_rows (eventual_of_cofinal _ first) (eventual_of_cofinal _ second)

theorem cofinal_of_infinity (y : PTm 1) (h : samplesAtInfinity y) : cofinalSamples y :=
  fun M x gen dom => h M x gen dom.high

theorem rh_of_nonstandard_samples (first : nonstandardSamples cutoff)
    (second : nonstandardSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_cofinal_samples (cofinal_of_infinity _ (infinity_of_nonstandard _ first))
    (cofinal_of_infinity _ (infinity_of_nonstandard _ second))

#print axioms eventual_of_cofinal
#print axioms rh_of_cofinal_samples
#print axioms cofinal_of_infinity
#print axioms rh_of_nonstandard_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
