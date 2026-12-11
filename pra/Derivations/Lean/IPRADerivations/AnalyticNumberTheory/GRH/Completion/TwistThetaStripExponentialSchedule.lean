import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripDampedPolynomial
import IPRADerivations.Analysis.Euler.CompactExhaustion.ParameterBounds.GaussianEulerExponentCompactBounds

/-! # Radius and Taylor cutoff for the damped theta strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripExponentialSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open TwistThetaStripDampedPolynomial (damped exponent slope damping prefactor)
open TwistThetaStripNormalizationSchedule
  (exponentRadius dampingDenominator damping_denominator_positive slopeIndex stripHeight)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalMetric (bounded)
open GaussianRationalHorner (qmul qadd)
open RationalGaussianEmbedding (embed)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianGammaCanonicalExponent (constantF constant_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fraction_disk (a b R : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le a (R*b)) : Γ ⊢[PRAAx] bounded (embed (fraction a b)) R one :=
  bound_congr (GaussianStirlingOddCoefficients.fraction_embed a b hb).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianEulerExponentCompactBounds.fraction_bound a b R hb h)

private theorem log_two_disk (p : PTm n) :
    Γ ⊢[PRAAx] bounded (embed (CountedDiskDyadicLog.logTwo p)) one one := by
  let L := CountedDiskDyadicLog.logTwo p
  let a := GaussianPositiveRealArithmetic.numerator L
  let b := RationalSupMetric.denominatorOf L
  have hb : Γ ⊢[PRAAx] le one b := RationalArgmin.denominator_positive L
  have r : Γ ⊢[PRAAx] RationalArithmetic.represents L (ZT.ofNat a) b :=
    GaussianPositiveRealArithmetic.natural_representation L (CountedDiskDyadicLog.logTwo_sign p)
  have h : Γ ⊢[PRAAx] le (one*a) (one*b) :=
    GaussianRationalMetric.comparison_to_cleared L (fraction one one) a one b one r
      (fraction_represents _ _ (le_refl one)) (CountedDiskDyadicLog.logTwo_upper p)
  have rep := RationalGaussianEmbedding.embed_from_representation L (ZT.ofNat a) b r
  have norm : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq
      (RationalGaussianEmbedding.native (ZT.ofNat a)) ≐ a*a := by
    apply deriveNat
    simp [ComplexLogarithmRemainder.normSq_eval, RationalGaussianEmbedding.native,
      ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
    ring
  exact GaussianRationalMetric.bounded_of_cleared _ _ _ one one hb (le_refl one) rep
    (le_congr (congrMul (.eqRefl _) norm).eqSymm (.eqRefl _) (by
      have hh := sq_le_sq h
      exact le_congr (by ipra_ring) (by ipra_ring) hh))

theorem slope_disk (S k p : PTm n) : Γ ⊢[PRAAx] bounded (slope S k p) (slopeIndex S k) one := by
  let J := slopeIndex S k
  have h : Γ ⊢[PRAAx] bounded (embed (fraction (two*J) (num 3))) J one :=
    fraction_disk _ _ _ (by ipra_pos) (by ipra_le!)
  have e := RationalGaussianEmbedding.embed_multiply (Γ := Γ) (fraction (two*J) (num 3))
    (CountedDiskDyadicLog.logTwo p)
  exact bound_congr e.eqSymm (Common.mul_one_right _) (.eqRefl _)
    (bounded_product_one h (log_two_disk p))

theorem damping_disk (h : PTm n) : Γ ⊢[PRAAx] bounded (damping h) one one :=
  fraction_disk _ _ _ (damping_denominator_positive h)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (damping_denominator_positive h))

/-- The computed exponent radius is valid at every point of the indicated disk,
independently of the harmonic observation precision. -/
theorem exponent_disk (S k h p z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (stripHeight S k h+two) one) :
    Γ ⊢[PRAAx] bounded (exponent S k h p z) (exponentRadius S k h) one := by
  have quad := bounded_product_one (bounded_product_one (damping_disk h) hz) hz
  have lin := bounded_product_one (slope_disk S k p) hz
  exact bound_congr (.eqRefl _) (by unfold exponentRadius; ipra_ring) (.eqRefl _)
    (GaussianRationalPowerDifference.bounded_sum_one quad lin)

def cutoff (S k h j : PTm n) : PTm n :=
  GaussianRadiusExponentialName.index (exponentRadius S k h) j

/-- The scheduled finite Taylor polynomial reads the original exponential
observation at its rational exponent, followed by the prefactor and input
polynomial. The harmonic precision `p` is independent of Taylor precision `j`. -/
theorem scheduled_evaluation (P N S k h p j z : PTm n)
    (hP : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length P ≐ succ N) :
    Γ ⊢[PRAAx] GaussianRationalHorner.evaluate (damped P N S k h p (cutoff S k h j)) z ≐
      qmul (prefactor S) (qmul
        (GaussianRadiusExponentialName.sample constantF (exponentRadius S k h) j (exponent S k h p z))
        (GaussianRationalHorner.evaluate P z)) := by
  let R := exponentRadius S k h
  let x := exponent S k h p z
  have read := (GaussianRadiusExponentialName.sample_at (Γ := Γ) constantF R j x).eqTrans (by
    unfold GaussianRadiusExponentialName.value GaussianRadiusExponentialName.query
    ipra_congr (GaussianRationalPolynomialExponential.scalarSum (var 0) (var 1) : PTm 2) with
      [constant_at (GaussianRadiusExponentialName.inputPrecision R j) x, Prf.eqRefl (GaussianRadiusExponentialName.index R j)] using [cutoff])
  exact (TwistThetaStripDampedPolynomial.damped_evaluation P N S k h p _ z hP).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (GaussianRationalSyntheticDivision.qmul_congr read.eqSymm (.eqRefl _)))

#print axioms exponent_disk
#print axioms scheduled_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripExponentialSchedule
