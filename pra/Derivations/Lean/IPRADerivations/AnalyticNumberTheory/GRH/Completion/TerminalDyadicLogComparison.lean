import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ThresholdComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicTwistChoice
import IPRADerivations.Combinatorics.WeightedTests.SpreadSelectionCount

/-! # Local comparisons at a smaller base logarithm

The ordinary loss is quadratic in the logarithm. The exceptional
loss is invariant after division by the square of its denominator.
Thus a lower estimate of the logarithm both raises the required
threshold and reduces the available index allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open GradedExponential (halfThreshold_antitone loss_allowance_mono)
open Products (fact)
open SpreadSelectionCount (stepCount le_step_count step_count_le)
open TerminalGainPrice (at_variable)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (denominator level liftMultiplier numerator ordinary smallNonsplit)
open private threshold_read from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicTwistChoice

variable {Γ : List (Fm PTm 1)} (z : SourceData) (a d : PTm 1)

def withLog : SourceData := { z with baseLogNum := a, baseLogDen := d }

theorem loss_at_lower_log (p : PTm 1)
    (fit : Γ ⊢[PRAAx] le (z.baseLogDen*a) (d*z.baseLogNum)) :
    Γ ⊢[PRAAx] le (z.baseLogDen*z.baseLogDen*inst2 (withLog z a d).signed.neg p (var 0))
      (d*d*inst2 z.signed.neg p (var 0)) := by
  simp only [SourceData.loss_at,at_variable,withLog,numerator,ordinary,level,denominator]
  ipra_le 𝔞 (smallNonsplit z.twist p z.far*num 4*quo (fact z.far) p*z.placeCount*
    (z.near*z.base)*liftMultiplier z.lifts p)*sl (Common.mul_le_mul fit fit)

theorem steps_at_lower_log (v : PTm 1)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one z.baseLogDen)
    (fit : Γ ⊢[PRAAx] le (z.baseLogDen*a) (d*z.baseLogNum)) :
    Γ ⊢[PRAAx] le (stepCount v one a d) (stepCount v one z.baseLogNum z.baseLogDen) := by
  apply le_step_count _ _ _ _ _ (le_refl _) hD
  apply Common.mul_cancel_le hd
  have pay := step_count_le v one a d (le_refl _) hd
  ipra_le 𝔞 z.baseLogDen*sl pay + 𝔞 (num 3*v)*sl fit

theorem index_at_lower_log (P U V p : PTm 1)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one z.baseLogDen)
    (fit : Γ ⊢[PRAAx] le (z.baseLogDen*a) (d*z.baseLogNum)) (count : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] le (row (withLog z a d) P (U*one) p (var 0)) (row z P (V*one) p (var 0)) := by
  simp only [row,at_variable]
  exact loss_allowance_mono (num 9*P) (two*fact z.far)
    (Common.one_le_two_mul _ (factorial_positive _)) (Common.one_le_mul _ _ hD hD)
    (Common.one_le_mul _ _ hd hd) (mul_le_mul_right _ count) (loss_at_lower_log z a d p fit)

theorem threshold_at_lower_log (p : PTm 1)
    (hm : Γ ⊢[PRAAx] le one z.lifts)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one z.baseLogDen)
    (fit : Γ ⊢[PRAAx] le (z.baseLogDen*a) (d*z.baseLogNum)) :
    Γ ⊢[PRAAx] zle ((thresholdRow z).val p (var 0))
      ((thresholdRow (withLog z a d)).val p (var 0)) := by
  have half : Γ ⊢[PRAAx] zle (z.primeThreshold p) ((withLog z a d).primeThreshold p) :=
    halfThreshold_antitone z.lifts (fact z.far) (z.singleGain p) hm (factorial_positive _)
      (Common.one_le_mul _ _ hD hD) (Common.one_le_mul _ _ hd hd) (loss_at_lower_log z a d p fit)
  rw [threshold_read,threshold_read]
  ipra_zle [stackThreshold,levelThreshold,withLog]
    𝔞 (smallNonsplit z.twist p z.far*z.lifts)*zsl half

#print axioms loss_at_lower_log
#print axioms steps_at_lower_log
#print axioms index_at_lower_log
#print axioms threshold_at_lower_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
