import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddSpatialNamed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianParityVariation

/-! Read the parity-zero Gaussian at the original physical coordinate,
including the center of the period. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNamedEvenCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFourierMomentCommonGrid (weight)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (canonical qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power_zero)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianCoefficientComparison (spatial_coefficient)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaGaussianUniformCoefficientBudget (spatialError coefficient_units_positive spatial_error_monotone)
open TwistThetaOrdinaryAmplitudes (plainBody plain_at)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare physical_gaussian)
open TwistThetaOriginalCoefficients (originalTerm)
open TwistThetaOriginalGaussian (weightF weightData positiveData)
open TwistThetaReciprocalGaussianCoefficient (coefficientUnits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_zero (A B x p : PTm n) :
    Γ ⊢[PRAAx] sample A B zero x p ≐ ap2 weightF p (weightData A B x) := by
  have can : Γ ⊢[PRAAx] canonical (ap2 weightF p (weightData A B x)) :=
    GaussianNameReciprocal.name_canonical (GaussianRadiusExponentialName.nameF GaussianPiRationalScale.nameF)
      zero (positiveData A B x) p
  exact (qmul_congr (power_zero _) (.eqRefl _)).eqTrans (one_mul_canonical _ can)

theorem original_even_at (p i U V x z : PTm n) :
    Γ ⊢[PRAAx] originalTerm plainBody i U V zero p x z ≐ ap2 weightF p (weightData (succ i*U) V z) := by
  unfold originalTerm
  rw [plain_at]
  exact (one_mul_canonical _ (GaussianRationalHorner.qmul_canonical _ _)).eqTrans (sample_zero _ _ _ _)

/-- A single physical observation. Every spatial index up to N uses
the same error, irrespective of the conductor or character. -/
theorem spatial_at (p h q P i U V N x : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hV : Γ ⊢[PRAAx] le one V) (small : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] distanceBounded (weight p i P (numeratorSquare h P U) (denominatorSquare h V))
      (sample (i*U) V zero x p) (spatialError p h q (U*N) x) (coefficientUnits p h q) := by
  have index := le_congr (mul_comm U i) (.eqRefl _) (mul_le_mul_left U small)
  have near := spatial_coefficient p h q (i*U) V x hV
  exact distance_congr (physical_gaussian p h P i U V hP hV).eqSymm (sample_zero _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_radius_mono_same (coefficient_units_positive p h q)
      (spatial_error_monotone p h q (i*U) (U*N) x index) near)

#print axioms sample_zero
#print axioms original_even_at
#print axioms spatial_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNamedEvenCoefficient
