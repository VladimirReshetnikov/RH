import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMomentFromRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalNonsquareRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalSquareRows

/-! The finite second moment of the original Gaussian theta coefficients,
with both pair branches estimated at their computed observation clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalSecondMoment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaTimeEnvelope (lateTimeNumerator lateTimeDenominator late_time_radius)
open TwistThetaTimedMoment (timedMoment)
open TwistThetaMomentBudget (totalCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def momentNumerator (T k U V timePrecision : PTm n) : PTm n :=
  T*T*lateTimeNumerator timePrecision k U V*totalCost k

/-- The literal finite timed theta moment has the original constant
(315(1+2k)^3), times the prime cutoff and the common late time radius. -/
theorem original_second_moment_bound (f : PTm 2) (N T U V j coefficientPrecision amplitudeData piData
    k timePrecision reciprocalPrecision : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (scale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N amplitudeData) :
    Γ ⊢[PRAAx] bounded
      (timedMoment (originalBody f) N (T*T) U V (originalData U V j coefficientPrecision amplitudeData piData))
      (momentNumerator T k U V timePrecision) (lateTimeDenominator timePrecision k U V) := by
  have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hV scale)) (.eqRefl (T*U)))
  have hTime := late_time_radius timePrecision timePrecision k U V hk hU hV (le_refl timePrecision)
  have square := TwistThetaOriginalSquareRows.square_rows f N T U V j coefficientPrecision
    amplitudeData piData k timePrecision reciprocalPrecision hk hN hV scale hj coef
  have nonsquare := TwistThetaOriginalNonsquareRows.nonsquare_rows f N T U V j coefficientPrecision
    amplitudeData piData k timePrecision reciprocalPrecision hk hN hV scale hj coef
  exact TwistThetaMomentFromRows.from_rows (originalBody f) N T U V
    (originalData U V j coefficientPrecision amplitudeData piData) k reciprocalPrecision
    (lateTimeNumerator timePrecision k U V) (lateTimeDenominator timePrecision k U V)
    hN hk hTime.andE₁ square nonsquare

#print axioms original_second_moment_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalSecondMoment
