import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryDominantCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryEventualRows

/-! It suffices to find samples when the cutoff exceeds every term in the query. Compactness extracts a bound depending on the query, then the interval transfer absorbs it into the initial index. -/

set_option autoImplicit false
set_option maxHeartbeats 1340000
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

def cofinalSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Calibrated r.movingInputs (movingOrder r.tailOrder) (theory M x))

theorem eventual_of_cofinal (y : PTm 1) (h : cofinalSamples y) :
    ∃ k, eventualNear y k := by
  let r := (ordinary y).actual cutoff y
  let t := r.tailOrder
  letI : Inhabited (PTm 1) := ⟨zero⟩
  refine TerminalHenkin.uniform (r.cofinalGuard t) (nearRow r.movingInputs (movingOrder t))
    cutoffCoordinate queryBound directed (retained r t) (.qf (le_QF _ _)) ?_
  intro M x guard high
  have dom : dominates M x := high
  exact row_from_hull y M x guard (h (hull M x) (point M x) (generated M x) dom.down
    (TerminalModelHull.guard M x r t guard))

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
