import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripInteriorExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripRightBoundary
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianNamedDyadicExponentialBound
import IPRADerivations.Foundations.PowerTactics

/-! # Recovering the unnormalized polynomial at a target point -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripInteriorRecovery

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate horner_canonical qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianGammaCanonicalExponent (constantF)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_numerator_norm)
open CountedDiskDyadicLog (scaled logTwo logTwo_sign)
open TwistThetaStripDampedPolynomial (damped exponent prefactor)
open TwistThetaStripExponentialSchedule (cutoff exponent_disk scheduled_evaluation)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripNormalizationSchedule (exponentRadius stripHeight)
open TwistThetaStripInteriorSchedule (gainIndex gain_index_lower rounded_gain)
open TwistThetaStripInteriorExponent (interiorIndex exponent_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recoveredIndex (S k : PTm n) : PTm n := monus (gainIndex S k) (num 3)

def commonHarmonicClock (S k : PTm n) : PTm n :=
  TwistThetaStripRightBoundary.harmonicClock S k+
    GaussianDyadicLogObservationOrder.clock (two*recoveredIndex S k)

private theorem prefactor_lower (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] lower (prefactor S) one (pw S (num 4)) := by
  let P := pw S (num 4)
  have hP := pw_one_le hS (num 4)
  have norm : Γ ⊢[PRAAx] le (one*one*(P*P))
      (P*P*ComplexLogarithmRemainder.normSq (radiusNumerator one)) :=
    le_congr (by ipra_ring) ((congrMul (.eqRefl (P*P)) (radius_numerator_norm one)).eqTrans (by ipra_ring)).eqSymm
      (le_refl (P*P))
  have ref := lower_from_representation (radiusPoint one P) (radiusNumerator one) P one P hP hP
    (radius_represents one P hP) norm
  have eq := (GaussianStirlingOddCoefficients.fraction_embed one P hP).eqTrans
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point one P hP)
  exact lower_congr eq.eqSymm (.eqRefl _) (.eqRefl _) ref

private theorem index_room (S k : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hS : Γ ⊢[PRAAx] le (pw two k) S) :
    Γ ⊢[PRAAx] le (succ (two*recoveredIndex S k)) (interiorIndex S k) := by
  let r := gainIndex S k
  let K := recoveredIndex S k
  have enough : Γ ⊢[PRAAx] le (num 3) r := le_trans (by ipra_le!) (gain_index_lower S k hk hS)
  have split : Γ ⊢[PRAAx] r ≐ two+succ K :=
    (eq_add_of_le enough).eqTrans (by dsimp only [K, recoveredIndex]; ipra_ring)
  have shape : Γ ⊢[PRAAx] monus r two ≐ succ K :=
    (congrMonus split (.eqRefl two)).eqTrans (add_monus' (succ K) two)
  have first : Γ ⊢[PRAAx] le (succ (two*K)) (two*succ K) := by ipra_le!
  exact le_congr (.eqRefl _) (congrMul (.eqRefl two) shape.eqSymm) first

private theorem scaled_order (a b p : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (scaled a (logTwo p)) (scaled b (logTwo p)) := by
  have plain := fraction_order a one b one (le_refl one) (le_refl one)
    (le_congr (one_mul _).eqSymm (Common.mul_one_right _).eqSymm h)
  exact RationalArgmin.rationalLE_congr (RationalAlgebra.multiply_commutative _ _)
    (RationalAlgebra.multiply_commutative _ _)
    (RationalArithmetic.multiply_monotone (logTwo p) _ _ (logTwo_sign p) plain)

/-- An attained bound on the actual damped polynomial yields the stated
reciprocal-square bound for the original polynomial on the target strip. -/
theorem recover_at_target (P N S k h p j A D L : PTm n) (B : ZT n)
    (hk : Γ ⊢[PRAAx] le one k) (hS : Γ ⊢[PRAAx] le (pw two k) S)
    (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le (num 9*D) (k*A)) (hy : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock S k) p) (hj : Γ ⊢[PRAAx] le (num 5) j)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hz : Γ ⊢[PRAAx] bounded (node A B D) (stripHeight S k h+two) one)
    (hL : Γ ⊢[PRAAx] bounded
      (evaluate (damped P N S k h p (cutoff S k h j)) (node A B D)) L one) :
    Γ ⊢[PRAAx] bounded (evaluate P (node A B D)) (num 4*L) (pw two (num 20)*(S*S)) := by
  let K := recoveredIndex S k
  let m := two*K
  let U := pw S (num 4)
  let z := node A B D
  let x := exponent S k h p z
  let w := evaluate P z
  let e := GaussianRadiusExponentialName.sample constantF (exponentRadius S k h) j x
  let f := qmul (prefactor S) e
  have hS₀ := le_trans (pw_one_le Common.one_le_two k) hS
  have lowerExp := RationalArgmin.transitive (scaled_order _ _ p (index_room S k hk hS))
    (exponent_lower S k h p A D B hk hS hD hx hy)
  have hm : Γ ⊢[PRAAx] le (GaussianDyadicLogObservationOrder.clock m) p :=
    le_trans (le_add_left _ _) hp
  have expLow := GaussianNamedDyadicExponentialBound.constant_lower x (exponentRadius S k h) m p K j
    (exponent_disk S k h p z hz) (.eqRefl _) hm hj lowerExp
  have hU := pw_one_le hS₀ (num 4)
  have h4 : Γ ⊢[PRAAx] le one (num 4) := by ipra_pos
  have h4U := positive_product _ _ hU h4
  have fLow : Γ ⊢[PRAAx] lower f (unit K) (U*num 4) :=
    lower_congr (.eqRefl _) (one_mul _) (.eqRefl _)
      (product_lower _ _ _ _ _ _ hU h4 (prefactor_lower S hS₀) expLow)
  have poly : Γ ⊢[PRAAx] evaluate (damped P N S k h p (cutoff S k h j)) z ≐ qmul w f :=
    (scheduled_evaluation P N S k h p j z hP).eqTrans
      ((qmul_associative (prefactor S) e w).eqSymm.eqTrans (GaussianRationalPowerAlgebra.qmul_commutative f w))
  have fInv := inverse_bound f (unit K) (U*num 4) (unit_positive K) h4U fLow
  have canceled := reciprocal_identity_of_lower f (unit K) (U*num 4) (unit_positive K) h4U fLow
  have product := bounded_product_one_left (unit_positive K)
    (bound_congr poly (.eqRefl _) (.eqRefl _) hL) fInv
  have eq : Γ ⊢[PRAAx] qmul (qmul w f) (reciprocal f) ≐ w :=
    (qmul_associative w f (reciprocal f)).eqTrans
      ((qmul_congr (.eqRefl _) canceled).eqTrans
        (qmul_one_right w (horner_canonical P z (length P))))
  have out := bound_congr eq (.eqRefl _) (.eqRefl _) product
  have finalDen : Γ ⊢[PRAAx] le one (pw two (num 20)*(S*S)) :=
    positive_product _ _ (unit_positive (num 20)) (positive_product _ _ hS₀ hS₀)
  apply bounded_radius_mono _ _ _ _ _ (unit_positive K) finalDen _ out
  exact le_congr (by ipra_pow_eq using [U]) (.eqRefl _)
    (mul_le_mul_left (num 4*L) (rounded_gain S k hk hS))

#print axioms recover_at_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripInteriorRecovery
