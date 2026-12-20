import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalHenkinThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryGeneratedSamples

/-! Test only the nonstandard cutoff in the generated model. The cutoff is the first coordinate of the input, which can be much smaller than the input itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1490000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalContext (nearRow near_of_scalar)
open TerminalLatticeSample (Calibrated)
open TerminalModelGuard (theory maximal retained)
open TerminalModelHull (hull point generated reflect)
open TerminalModelNumerals (Generated)

variable {Γ : List (Fm PTm 1)}

def samplesAtInfinity (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x →
    M.Nonstandard (M.tm.eval cutoffCoordinate ![x]) →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Calibrated r.movingInputs (movingOrder r.tailOrder) (theory M x))

theorem row_from_hull (y : PTm 1) (M : PRAModel) (x : M.V) :
    let r := (ordinary y).actual cutoff y
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Calibrated r.movingInputs (movingOrder r.tailOrder)
      (theory (hull M x) (point M x))) →
    M.tm.Holds (nearRow r.movingInputs (movingOrder r.tailOrder)) ![x] := by
  intro r guard sample
  let t := r.tailOrder
  have down := TerminalModelHull.guard M x r t guard
  exact reflect M x (le_QF _ _) (near_of_scalar r.movingInputs (movingOrder t) (r.cofinalGuard t)
    (r.cofinal_source t) (r.cofinal_large t) (maximal (hull M x) (point M x)) down
    (scalar_of_point y (hull M x) (point M x) down sample))

theorem row_at_infinity (y : PTm 1) (h : samplesAtInfinity y) (M : PRAModel) (x : M.V) :
    let r := (ordinary y).actual cutoff y
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    M.Nonstandard (M.tm.eval cutoffCoordinate ![x]) →
    M.tm.Holds (nearRow r.movingInputs (movingOrder r.tailOrder)) ![x] := by
  intro r guard high
  have far := TerminalHenkin.descend M x cutoffCoordinate high
  exact row_from_hull y M x guard (h (hull M x) (point M x) (generated M x) far
    (TerminalModelHull.guard M x r r.tailOrder guard))

theorem eventual_of_samples (y : PTm 1) (h : samplesAtInfinity y) :
    let r := (ordinary y).actual cutoff y
    ∃ k : ℕ, [r.cofinalGuard r.tailOrder,le (num k) cutoffCoordinate] ⊢[PRAAx]
      nearRow r.movingInputs (movingOrder r.tailOrder) := by
  intro r
  exact TerminalHenkin.threshold _ _ cutoffCoordinate (retained r r.tailOrder)
    (.qf (le_QF _ _)) (row_at_infinity y h)

#print axioms row_from_hull
#print axioms row_at_infinity
#print axioms eventual_of_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
