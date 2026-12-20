import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRealEnergy
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianSquareReading

/-! Read a squared norm on the common rational denominator.
The nonnegative real order used by the trace estimate gives
an ordinary metric bound on the coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul represents)
open GaussianRationalMetric (bounded qsub)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open ComplexLogarithmRemainder (normSq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def square (z : PTm n) := qmul (point z) z

ipra_subst square

theorem square_value (z : PTm n) :
    Γ ⊢[PRAAx] represents (square z) (RationalGaussianEmbedding.native (ZT.ofNat (normSq (rawGaussian z)))) (rawDen z*rawDen z) :=
  GaussianSquareReading.square_represents (raw_den_positive z) (raw_represents z)

theorem square_positive (z : PTm n) : Γ ⊢[PRAAx] positive (square z) :=
  GaussianRealEnergy.norm_positive z

export GaussianSquareReading (natural_at real_read)

theorem radius_of_square (z a K : PTm n)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (square z)))
    (hk : Γ ⊢[PRAAx] le a (K*K)) :
    Γ ⊢[PRAAx] bounded z K one := by
  have hd := raw_den_positive (Γ := Γ) z
  have f := GaussianSquareReading.numerator_le_of_positive_sub
    (Common.one_le_mul _ _ hd hd) (square_value z) h
  apply GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ hd (le_refl one) (raw_represents z)
  exact le_congr ((congrMul (one_mul one) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
    (.eqRefl _) (le_trans f (mul_le_mul_right (rawDen z*rawDen z) hk))

#print axioms square_value
#print axioms square_positive
#print axioms radius_of_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
