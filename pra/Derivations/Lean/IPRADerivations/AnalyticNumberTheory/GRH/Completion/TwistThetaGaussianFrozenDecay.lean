import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGammaFrozenPiScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianShiftIdentity
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerPositiveScalingIntegrand
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialConstantPowers
import IPRADerivations.Analysis.Integration.Moments.GaussianMomentReflection
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedFrozenScalarOrder
import IPRADerivations.Analysis.Names.Rates.Scaling.GaussianBoundedConstantProductRate

/-!
# The literal theta Gaussian and the frozen Euler decay

The observation of Pi is chosen with a bound on the squared time.
The choice is independent of the time denominator and of the actual
theta and Euler observation schedules.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianFrozenDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianFastValueCut (exponent query_budget)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNamedInverseRate (independentRate)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianSignedNameExponentialOrder (constant_equal_cross constant_input)
open TwistThetaGammaFrozenPiScale (numerator denominator frozen_domain)
open TwistThetaGammaPiLog (piF piCap pi_source)
open TwistThetaGaussianShiftIdentity (argumentF signedExpF radius signedExpData signed_input weight_signed piBound)
open TwistThetaOriginalGaussian (weightF weightData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frozenClock (s W x : PTm n) : PTm n :=
  exponent W (exponent (GaussianRadiusExponentialLipschitzRate.factor (W*piBound x)) s)

def frozenNumerator (k A : PTm n) : PTm n := numerator k *(A*A)
def frozenDenominator (k B : PTm n) : PTm n := denominator k *(B*B)

private theorem frozen_value (k x : PTm n) :
    Γ ⊢[PRAAx] ap2 piF k x ≐ radiusPoint (numerator k) (denominator k) := by
  have atZero := GaussianNamedPositiveLogarithm.decoded_value piF k zero one piCap (pi_source (Γ := Γ))
  exact ((TwistThetaGaussianSchedule.pi_sample_at k x).eqTrans
    (TwistThetaGaussianSchedule.pi_sample_at k zero).eqSymm).eqTrans
      (atZero.eqSymm.eqTrans (GaussianEulerDecayFactorBounds.fraction_is_radius_point _ _ (frozen_domain k).andE₂))

private theorem frozen_decay_point (k A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qmul (GaussianPiRationalScale.point true (A*A) (B*B))
      (radiusPoint (numerator k) (denominator k)) ≐ decayPoint (frozenNumerator k A) (frozenDenominator k B) := by
  let c := numerator k
  let d := denominator k
  let P := A*A
  let Q := B*B
  let u := radiusPoint P Q
  let v := radiusPoint c d
  have hQ := Common.one_le_mul B B hB hB
  have hd := (frozen_domain (Γ := Γ) k).andE₂
  have fn : Γ ⊢[PRAAx] qnegative u ≐ GaussianPiRationalScale.point true P Q :=
    GaussianPiRationalScale.point_negate false P Q hQ
  have times := (qmul_commutative (Γ := Γ) u v).eqTrans (radius_multiply c d P Q hd hQ)
  have out := (qmul_congr fn.eqSymm (.eqRefl v)).eqTrans
    ((qmul_commutative (qnegative u) v).eqTrans (GaussianMomentReflection.negative_right_product v u))
  have dim := GaussianEulerDecayFactorBounds.fraction_is_radius_point (c*P) (d*Q) (Common.one_le_mul _ _ hd hQ)
  exact out.eqTrans (NameTactics.qnegative_congr ((qmul_commutative v u).eqTrans (times.eqTrans dim.eqSymm)))

private theorem signed_clock_overlap (A B W x : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hW : Γ ⊢[PRAAx] le A (W*B)) : Γ ⊢[PRAAx]
    crossEquivalent signedExpF signedExpF (signedExpData true A B x)
      (GaussianRadiusExponentialName.data (W*piBound x) (GaussianPiRationalScale.data true A B W x)) := by
  have room : Γ ⊢[PRAAx] le A (A*B) := le_congr (Common.mul_one_right A) (.eqRefl _) (mul_le_mul_left A hB)
  have old := GaussianPiRationalScale.ordinary true A B A x hB room
  have new := GaussianPiRationalScale.ordinary true A B W x hB hW
  exact GaussianExponentialRadiusIndependence.independent_radii_proper argumentF argumentF
    (radius A x) (W*piBound x) _ _ (signed_input true A B x hB)
    (GaussianPiRationalScale.exponential_input true A B W x hB hW) (cross_trans _ _ _ _ _ _ old (cross_symm _ _ _ _ new))

/-- The ordinary quadratic Euler kernel uses the same Gaussian at a fixed Pi scale, with the explicit dyadic freeze allowance. -/
theorem original_decay_rate (s k A B W x : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hW : Γ ⊢[PRAAx] le (A*A) (W*(B*B))) (hk : Γ ⊢[PRAAx] le (frozenClock s W x) k) :
    Γ ⊢[PRAAx] independentRate weightF decayF (weightData A B x)
      (decayData (frozenNumerator k A) (frozenDenominator k B)) one (unit s) := by
  let P := A*A
  let Q := B*B
  let S := W*piBound x
  let K := GaussianRadiusExponentialLipschitzRate.factor S
  let t := exponent K s
  let u := GaussianPiRationalScale.point true P Q
  let v := radiusPoint (numerator k) (denominator k)
  let dy := decayPoint (frozenNumerator k A) (frozenDenominator k B)
  let y := GaussianPiRationalScale.data true P Q W x
  let C := GaussianBoundedConstantProductName.nameF constantF
  let c := GaussianBoundedConstantProductName.data W u v
  have hQ := Common.one_le_mul B B hB hB
  have ph := GaussianGammaHalfPiName.name_regular (Γ := Γ) x
  have hu := GaussianPiRationalScale.point_bound true P Q W one hQ (le_refl one)
    (le_congr (by dsimp only [P]; ipra_ring) (.eqRefl _) hW)
  have hpi : Γ ⊢[PRAAx] independentRate piF constantF x v one (unit k) :=
    GaussianNamedFrozenScalarOrder.own_rate piF x k k v ph (le_refl k) (frozen_value k x)
  have raw := GaussianBoundedConstantProductRate.original_rate piF constantF W u x v one (unit k) (unit_positive k) hu hpi
  have h := GaussianNamedDifferenceRate.rate_parameters_congr _ _ _ _ _ _ W _
    (by ipra_ring) (.eqRefl _) raw
  have d := GaussianSignedNameExponentialOrder.constant_equal_cross (qmul u v) dy (frozen_decay_point k A B hB)
  have ce := cross_trans C _ _ c _ _
    (GaussianBoundedConstantProductName.ordinary_product_identity constantF W u v (.andI (constant_regular v) hu))
    (cross_trans _ _ _ _ _ _ (GaussianExponentialConstantPowers.constant_product u v) d)
  have iy := GaussianPiRationalScale.exponential_input true P Q W x hQ hW
  have input := GaussianNamedRateTransport.transport argumentF C argumentF constantF y c y dy W (unit k)
    (unit_positive k) h (GaussianNameEquivalence.cross_refl _ _ iy.andE₁) (cross_symm _ _ _ _ ce)
  have paid := GaussianEulerNamedPowerScalingPowerFrozen.unit_rate_after argumentF constantF y dy W k t hk input
  have hv : Γ ⊢[PRAAx] bounded v (piBound x) one := bound_congr (frozen_value k x) (.eqRefl _) (.eqRefl _)
    (GaussianNameBounds.sample_bound piF x k ph)
  have hd : Γ ⊢[PRAAx] bounded dy S one := bound_congr (frozen_decay_point k A B hB) (.eqRefl _)
    (Common.mul_one_right _) (bounded_product u v W one (piBound x) one (le_refl one) (le_refl one) hu hv)
  have id := constant_input dy S hd
  have expRate := GaussianRadiusExponentialLipschitzRate.independent_rate argumentF constantF S y dy one (unit t)
    (.andI (unit_positive t) (.andI iy (.andI id paid)))
  have left := cross_trans _ _ _ _ _ _ (weight_signed A B x hB) (signed_clock_overlap P Q W x hQ hW)
  have right := GaussianExponentialRadiusIndependence.same_input_cross constantF (GaussianNameBounds.U constantF dy)
    S dy (GaussianGammaFiniteApproximantName.exponential_input _ _ (constant_regular dy)) id
  have moved := GaussianNamedRateTransport.transport _ _ weightF decayF _ _ (weightData A B x)
    (decayData (frozenNumerator k A) (frozenDenominator k B)) (K*one) (unit t) (unit_positive t)
    expRate left right
  exact GaussianNamedRateRadius.weaken _ _ _ _ _ _ _ _ (unit_positive t) (unit_positive s)
    (le_congr (by ipra_ring) (by ipra_ring) (query_budget K s)) moved

#print axioms original_decay_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianFrozenDecay
