import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerFinalScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerRefutation

/-!
# Substitution in the threshold of the tower statement

* `subst_threshold`: the substitution lemma for the term `PrimeWindowTowerFinalScale.threshold M A`,
  and those for the terms of which it is composed.
* `supplyThreshold`: the threshold as a term in the two variables `M = var 0`, `A = var 1`.
* `inst_supply_threshold`: its value at two terms.
* `context_large`: in the context `towerContext supplyThreshold` the width is at least
  `threshold M A`.
* `context_level_bound`: in every context `towerContext T` the level is at most `W^A`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open PrimeWindowNonrealNewmanScale (exponentFloor)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerRefutation (towerContext towerGuards)
open PrimeWindowTowerScheduleClassSum (towerThreshold)

namespace Constants

open PrincipalRightUniformDerivative (derivativeCap innerNumerator outerNumerator valueCap)

ipra_subst innerNumerator [QuarticTaylorCoefficientProgram.subst_anchor, PTm.subst_num]
ipra_subst outerNumerator
ipra_subst derivativeCap
  [PrincipalTaylorUniformCoefficientBound.subst_sourceCoefficientCap]
ipra_subst valueCap
ipra_subst poleDenominator
ipra_subst collarScale
ipra_subst exponentFloor

end Constants

namespace RealConstants

open RetainedTaylorValueLipschitz (cap)
open RetainedEulerCenterReadback (lipschitz)
open PrimeWindowRealFixedNeighborhood (radiusDenominator)
open PrimeWindowRealScheduledDerivative (derivativeCap)
open PrimeWindowRealScheduledLogDerivative (logDerivativeCap)
open PrimeWindowRealNewmanGuard (threshold)

ipra_subst cap [RetainedTaylorDegreeBudget.subst_magnitude,
  RetainedTaylorDegreeBudget.subst_outerNumerator]
ipra_subst lipschitz
ipra_subst radiusDenominator
ipra_subst derivativeCap
ipra_subst logDerivativeCap
ipra_subst threshold

end RealConstants

open PrimeWindowTowerFinalScale

ipra_subst guardThreshold [RealConstants.subst_threshold, Constants.subst_exponentFloor]
ipra_subst towerThreshold [Constants.subst_collarScale, Constants.subst_derivativeCap,
  Constants.subst_poleDenominator]
ipra_subst levelExponent
ipra_subst centerIndex
ipra_subst scaleFloor
ipra_subst threshold

/-- **The threshold of the tower statement.** The variable `0` is the base `M` and the variable `1` is
the exponent `A`; the term contains no other variable. -/
def supplyThreshold : PTm 2 := threshold (var 0) (var 1)

/-- The threshold at two terms. -/
theorem inst_supply_threshold {n : ℕ} (M A : PTm n) :
    inst2 supplyThreshold M A = threshold M A := by
  simp only [inst2, supplyThreshold, subst_threshold, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- `threshold M A ≤ W`. -/
theorem context_large :
    towerContext supplyThreshold ⊢[PRAAx] le (threshold (var 1) (var 2)) (var 4) := by
  refine Prf.hyp ?_
  simp [towerContext, towerGuards, Fm.shift, inst_supply_threshold, subst_threshold]

/-- `M^e ≤ W^A`. -/
theorem context_level_bound (T : PTm 2) :
    towerContext T ⊢[PRAAx] le (pw (var 1) (var 3)) (pw (var 4) (var 2)) :=
  Prf.hyp (by simp [towerContext, towerGuards, Fm.shift, pw])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerFinalSubstitution
