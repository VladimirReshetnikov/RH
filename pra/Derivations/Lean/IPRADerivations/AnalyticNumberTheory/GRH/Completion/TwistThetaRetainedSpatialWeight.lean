import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNamedEvenCoefficient
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddPeriodization

/-! A frozen spatial coefficient on a conductor grid compared with
the original named Gaussian coefficient at its physical argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierOddPeriodization (firstWeight)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul ofGaussian_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (power_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaGaussianParityVariation renaming sample → originalWeight
open TwistThetaGaussianUniformCoefficientBudget (spatialError coefficient_units_positive)
open TwistThetaNamedEvenCoefficient (sample_zero)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare physical_coordinate)
open TwistThetaReciprocalGaussianCoefficient (coefficientUnits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The odd spatial normalization cancels the conductor at every
physical point, including the lattice origin. -/
theorem odd_at (p h q P i U V N x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V)
    (time : Γ ⊢[PRAAx] le U V) (small : Γ ⊢[PRAAx] le i N) :
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    Γ ⊢[PRAAx] distanceBounded (qmul (fraction (P*U) V) (firstWeight p i P c d))
      (originalWeight (i*U) V one x p) (N*spatialError p h q (U*N) x) (coefficientUnits p h q) := by
  intro c d
  let a := radiusPoint (i*U) V
  let G := weight p i P c d
  let W := ap2 TwistThetaOriginalGaussian.weightF p (TwistThetaOriginalGaussian.weightData (i*U) V x)
  have cap : Γ ⊢[PRAAx] le (i*U) (N*V) := Common.mul_le_mul small time
  have norm := bound_congr (fraction_is_radius_point (i*U) V hV) (.eqRefl _) (.eqRefl _)
    (fraction_bound (i*U) V N hV cap)
  have near := TwistThetaNamedEvenCoefficient.spatial_at p h q P i U V N x hP hV small
  have unweighted : Γ ⊢[PRAAx] distanceBounded G W (spatialError p h q (U*N) x) (coefficientUnits p h q) :=
    distance_congr (.eqRefl G) (sample_zero (i*U) V x p) (.eqRefl _) (.eqRefl _) near
  have scaled := distance_mul_left_one (coefficient_units_positive p h q) norm unweighted
  have left : Γ ⊢[PRAAx] qmul (fraction (P*U) V) (firstWeight p i P c d) ≐ qmul a G :=
    (qmul_associative (fraction (P*U) V) (fraction i P) G).eqSymm.eqTrans
      (qmul_congr (physical_coordinate P i U V hP hV) (.eqRefl G))
  have right : Γ ⊢[PRAAx] originalWeight (i*U) V one x p ≐ qmul a W :=
    qmul_congr (power_one a (ofGaussian_canonical _ _ hV)) (.eqRefl W)
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) scaled

#print axioms odd_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedSpatialWeight
