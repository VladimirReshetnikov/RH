import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCofinalSamples

/-! The computed-price criterion restricted to cutoffs above every unary primitive recursive bound on the query. Only existence at the given generator is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (scalarAtCutoff11 near_bound_of_scalar11)
open TerminalContext (Uses close nearRow)
open TerminalLatticeSample (Calibrated)
open TerminalModelGuard (theory maximal retained)
open TerminalModelHull (hull point generated reflect)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (Sample)
open TerminalModelNumerals (nonstandardSamples numeral_surjective)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalModelHull (truth)

variable {Γ : List (Fm PTm 1)}

def cofinalRates (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Sample r.movingInputs (movingOrder r.tailOrder) (theory M x))

theorem cofinal_of_rates (y : PTm 1) (h : cofinalRates y) : cofinalSamples y :=
  fun M x gen dom guard => calibrate_at y M x gen guard (h M x gen dom guard)

theorem rh_of_cofinal_rates (first : cofinalRates cutoff) (second : cofinalRates (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_cofinal_samples (cofinal_of_rates _ first) (cofinal_of_rates _ second)

#print axioms cofinal_of_rates
#print axioms rh_of_cofinal_rates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
