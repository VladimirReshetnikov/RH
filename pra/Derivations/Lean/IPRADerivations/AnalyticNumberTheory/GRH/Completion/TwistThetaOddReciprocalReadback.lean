import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianParityVariation
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhasePoint
import IPRADerivations.Analysis.Stirling.Expansions.OddSeries.GaussianStirlingOddCoefficients

/-! The normalized odd Fourier model reads the original parity-one
Gaussian coefficient, with the two physical reciprocal scales outside. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddReciprocalReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCompactRiemannName (fraction_congr)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianFourierPhasePoint (point)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (qmul ofGaussian_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (power_one qmul_shuffle)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianStirlingOddCoefficients (fraction_product)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaGaussianVariation (unit_sample)
open TwistThetaOriginalGaussian (weightF weightData subst_weightData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The reciprocal first-moment multiplier and the even Gaussian
normalization give the exact named parity-one sample. -/
theorem slope_readback_named (negative : Bool) (p U V j x : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] qmul (qmul (point negative one one) (fraction ((V*V)*j) (U*U)))
      (qmul (fraction V U) (ap2 weightF p (weightData (V*j) U x))) ≐
        qmul (qmul (point negative one one) (qmul (fraction V U) (fraction V U))) (sample (j*V) U one x p) := by
  let s := point negative (one : PTm n) one
  let R := fraction V U
  let F := fraction (j*V) U
  let G := ap2 weightF p (weightData (V*j) U x)
  have e : Γ ⊢[PRAAx] qmul R F ≐ fraction ((V*V)*j) (U*U) :=
    (fraction_product V U (j*V) U hU hU).eqTrans (fraction_congr _ _ _ _ (by ipra_ring) (.eqRefl _))
  have input : Γ ⊢[PRAAx] ap2 weightF p (weightData (j*V) U x) ≐ G := by
    ipra_congr (ap2 weightF (var 0) (weightData (var 1) (var 2) (var 3)) : PTm 4)
      with [.eqRefl p, mul_comm j V, .eqRefl U, .eqRefl x] using [subst_weightData]
  have monomial := (power_one (Γ := Γ) (radiusPoint (j*V) U) (ofGaussian_canonical _ _ hU)).eqTrans
    (fraction_is_radius_point (j*V) U hU).eqSymm
  have sampleRead : Γ ⊢[PRAAx] sample (j*V) U one x p ≐ qmul F G := qmul_congr monomial input
  exact (qmul_congr (qmul_congr (.eqRefl s) e.eqSymm) (.eqRefl _)).eqTrans
    ((qmul_associative s (qmul R F) (qmul R G)).eqTrans
      ((qmul_congr (.eqRefl s) (qmul_shuffle R F R G)).eqTrans
        ((qmul_associative s (qmul R R) (qmul F G)).eqSymm.eqTrans
          (qmul_congr (.eqRefl _) sampleRead.eqSymm))))

theorem named_factor_bound (p U V j x L : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (range : Γ ⊢[PRAAx] le V (L*U)) :
    Γ ⊢[PRAAx] bounded (qmul (fraction V U) (ap2 weightF p (weightData (V*j) U x))) (L*two) one := by
  have value := (unit_sample (V*j) U x p hU).andE₂
  have norm := bounded_product_one (fraction_bound V U L hU range) value
  exact GaussianCoefficientNameBounds.bounded_radius_mono_same (le_refl one)
    (mul_le_mul_left L Common.one_le_two) norm

#print axioms slope_readback_named
#print axioms named_factor_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddReciprocalReadback
