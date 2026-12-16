import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport

/-! # Left inverse of a scaled isometric embedding -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalDivision (reciprocal rationalEq_refl rationalEq_of_eq multiply_reciprocal_left)
open RationalPrimeValuation (nonzero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_left_inverse (G A s L m : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero s)
    (sim : Γ ⊢[PRAAx] matEq (metricGram G A L m) (scaleMat s (identityMat m) m m) m m) :
    let B := scaleMat (reciprocal s) (matMul (transpose A L m) G m L L) m L
    Γ ⊢[PRAAx] matEq (matMul B A m L m) (identityMat m) m m := by
  have cancel := scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_left s nz))
    (matEq_refl (identityMat m) m m)
  exact matEq_trans (scaleMat_mul_right _ _ A m L m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) sim)
      (matEq_trans (scaleMat_scaleMat _ _ _ m m) (matEq_trans cancel (scaleMat_one _ m m))))

theorem scaled_gram (G A s L m : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (nz : Γ ⊢[PRAAx] nonzero s)
    (sim : Γ ⊢[PRAAx] matEq (metricGram G A L m) (scaleMat s (identityMat m) m m) m m) :
    Γ ⊢[PRAAx] positivePivots (metricGram G A L m) m :=
  positivePivots_metricGram_of_leftInv G _ A L m sym piv (scaled_left_inverse G A s L m nz sim)

#print axioms scaled_gram

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
