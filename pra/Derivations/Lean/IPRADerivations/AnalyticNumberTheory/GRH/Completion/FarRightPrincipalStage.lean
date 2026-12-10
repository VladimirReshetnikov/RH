import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete
import IPRADerivations.Foundations.PowerTactics

/-!
# The Taylor stage of the Mellin identity is at least the requested level

`FarRightPoint.far_right_point_concrete` states the errors `2^-(k+1)` of the table links at the
level `2^-m` of the window identity; this needs `m ≤ twistStage r q d J b` for
`r = decayPrecision q d a b j H m` (its hypothesis `hm`). Both inequalities are read off the
definitions of the schedule:

* `stage_ge_precision`: `r ≤ twistStage r q d J b` for every `r`: the stage
  `taylorStage r q J b` contains the clock `progressionPrecision r b + 543` and
  `progressionPrecision r b = (r + binaryLength(…)) + 4`.
* `level_le_precision`: `m ≤ decayPrecision q d a b j H m`: the precision contains the summand
  `binaryLength(…) + ((m + 1) + 2)` of `TwistScheduleSmall.twistPrecisionLevel` at the chain level
  `m + 1`.
* `level_le_stage` (`hm`): `m ≤ twistStage (decayPrecision q d a b j H m) q d J b`.

Not proved here: nothing is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalStage

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (decayPrecision)
open TwistScheduleSmall (twistStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The Taylor stage of the twisted identity is at least the requested precision. -/
theorem stage_ge_precision (r q d J b : PTm n) : Γ ⊢[PRAAx] le r (twistStage r q d J b) := by
  unfold twistStage StageOneOverlapLogDerivative.taylorStage RetainedTaylorEvaluationName.clock
    StageOneOverlapLogDerivative.progressionPrecision
    PrimeRemainderRetainedDerivativeClock.logPrecision StageOneOverlapLogDerivative.workingPrecision
  ipra_le!

/-- The requested precision of the concrete grid is at least the level `m`. -/
theorem level_le_precision (q d a b j H m : PTm n) :
    Γ ⊢[PRAAx] le m (decayPrecision q d a b j H m) := by
  unfold decayPrecision DecayScheduleSmall.decayPrecisionLevel
    TwistScheduleSmall.twistPrecisionLevel
  ipra_le!

/-- **The level is at most the Taylor stage** (`hm` of `far_right_point_concrete`). -/
theorem level_le_stage (q d J a b H j m : PTm n) :
    Γ ⊢[PRAAx] le m (twistStage (decayPrecision q d a b j H m) q d J b) :=
  le_trans (level_le_precision q d a b j H m) (stage_ge_precision _ q d J b)

#print axioms level_le_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalStage
