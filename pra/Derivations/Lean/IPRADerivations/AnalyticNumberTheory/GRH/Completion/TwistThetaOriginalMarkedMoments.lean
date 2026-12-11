import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalSecondMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMarkedFirstMoment
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianCoordinateRadius
import IPRADerivations.Analysis.Geometry.Distances.GaussianRelativeNormTriangle

/-! The finite original theta second-moment bound controls both the marked
squared norms and the square of the marked first moment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalMarkedMoments

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianRationalMetric (bounded bounded_to_cleared)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply multiply_monotone order_of_representations)
open RationalConvexSecants (scale)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open TwistChoiceSelection (parameters markedCount)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaOriginalSecondMoment (momentNumerator original_second_moment_bound)
open TwistThetaTimeEnvelope (lateTimeDenominator late_time_radius)
open TwistThetaTimedMoment (timedMoment)
open TwistThetaTimedMarkedMoment (timedMarkedMoment timed_marked_moment_le)
open TwistThetaMarkedFirstMoment (envelopeBound firstMoment marked_first_moment_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The real coordinate inherits the same scalar upper bound as the
Euclidean radius, even when its signed numerator is negative. -/
private theorem real_le_of_bound (z A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (bound : Γ ⊢[PRAAx] bounded z A B) : Γ ⊢[PRAAx] rationalLE (fstT z) (fraction A B) := by
  let E := rawDen z
  let g := rawGaussian z
  let a := re g
  have hE := raw_den_positive (Γ := Γ) z
  have rep := raw_represents (Γ := Γ) z
  have cleared := bounded_to_cleared z g E A B hE hB rep bound
  have coordinate := (GaussianCoordinateRadius.native_coordinates g A B E cleared).andE₁
  have signed := PolynomialBisection.zle_scale B (GaussianRelativeNormTriangle.signed_le_absolute (Γ := Γ) a)
  apply order_of_representations _ _ a (ZT.ofNat A) E B rep.andE₁ (fraction_represents A B hB) hE hB
  ipra_zle! with [signed, coordinate]

def momentRadius (T k U V timePrecision : PTm n) : PTm n :=
  fraction (momentNumerator T k U V timePrecision) (lateTimeDenominator timePrecision k U V)

theorem original_second_moment_le (f : PTm 2) (N T U V j coefficientPrecision amplitudeData piData
    k timePrecision reciprocalPrecision : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (hScale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N amplitudeData) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (timedMoment (originalBody f) N (T*T) U V (originalData U V j coefficientPrecision amplitudeData piData)))
      (momentRadius T k U V timePrecision) := by
  have hU := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hV hScale)) (.eqRefl (T*U)))
  have hTime := late_time_radius timePrecision timePrecision k U V hk hU hV (le_refl timePrecision)
  exact real_le_of_bound _ _ _ hTime.andE₁ (original_second_moment_bound f N T U V j
    coefficientPrecision amplitudeData piData k timePrecision reciprocalPrecision hk hN hV hScale hj coef)

/-- The same explicit upper bound applies after marking the original
prime candidates, with their actual inclusive mask. -/
theorem original_marked_second_moment_le (f detector : PTm 2) (N T U V j coefficientPrecision amplitudeData piData
    k timePrecision reciprocalPrecision modulus residue detectorData : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (hScale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N amplitudeData) :
    Γ ⊢[PRAAx] rationalLE
      (timedMarkedMoment (originalBody f) detector N (T*T) U V
        (originalData U V j coefficientPrecision amplitudeData piData) (parameters modulus residue detectorData))
      (momentRadius T k U V timePrecision) :=
  transitive (timed_marked_moment_le (originalBody f) detector N (T*T) U V
    (originalData U V j coefficientPrecision amplitudeData piData) modulus residue detectorData hV)
    (original_second_moment_le f N T U V j coefficientPrecision amplitudeData piData k timePrecision
      reciprocalPrecision hk hN hV hScale hj coef)

/-- A nonnegative envelope of the marked timed theta values has squared
first moment at most the marked count times the explicit second-moment bound. -/
theorem original_marked_first_moment_le (f detector envelope : PTm 2) (N T U V j coefficientPrecision
    amplitudeData piData k timePrecision reciprocalPrecision modulus residue detectorData envelopeData : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (hScale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N amplitudeData)
    (positive : Γ ⊢[PRAAx] nonnegativeRows envelope (T*T) envelopeData)
    (domination : Γ ⊢[PRAAx] envelopeBound (originalBody f) detector envelope N (T*T) U V
      (originalData U V j coefficientPrecision amplitudeData piData)
      (parameters modulus residue detectorData) envelopeData) :
    let y := parameters modulus residue detectorData
    let first := firstMoment detector envelope (T*T) y envelopeData
    Γ ⊢[PRAAx] rationalLE (multiply first first)
      (scale (markedCount detector (T*T) y) (momentRadius T k U V timePrecision)) := by
  intro y first
  have marked := marked_first_moment_le (originalBody f) detector envelope N (T*T) U V
    (originalData U V j coefficientPrecision amplitudeData piData) modulus residue detectorData envelopeData
    hV positive domination
  have whole := original_second_moment_le f N T U V j coefficientPrecision amplitudeData piData k timePrecision
    reciprocalPrecision hk hN hV hScale hj coef
  exact transitive marked (multiply_monotone _ _ _ (natCode_nonnegative (markedCount detector (T*T) y)) whole)

#print axioms original_marked_second_moment_le
#print axioms original_marked_first_moment_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalMarkedMoments
