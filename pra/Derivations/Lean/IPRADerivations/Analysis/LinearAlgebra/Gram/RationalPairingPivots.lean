import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Positive Gram pivots from an invertible pairing

If L Y is invertible, its inverse times L is a left inverse for Y.
For a pairing with a positive integer multiplier, first rescale L
by the reciprocal multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuation (nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalLocalInversion (scaleMat scaleMat_mul_right
  scaleMat_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalDivision (reciprocal positive_nonzero multiply_reciprocal_left rationalEq_of_eq rationalEq_refl)
open private positive_natCode_of_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pivots_of_invertible_product (G L Y b m Z : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant Z m))
    (eq : Γ ⊢[PRAAx] matEq (matMul L Y m b m) Z m m) :
    Γ ⊢[PRAAx] positivePivots (metricGram G Y b m) m := by
  let U := ratInv Z m
  refine positivePivots_metricGram_of_leftInv G (matMul U L m m b) Y b m sg pg ?_
  exact matEq_trans (matMul_assoc U L Y m m b m)
    (matEq_trans (matMul_congr_right U m m m eq) (ratInv_mul_left Z m nz))

theorem pairing_pivots (G X Y b m : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (pairing G X Y b m) m)) :
    Γ ⊢[PRAAx] positivePivots (metricGram G Y b m) m :=
  pivots_of_invertible_product G (matMul (transpose X b m) G m b b) Y b m _ sg pg nz
    (matEq_refl _ m m)

theorem scaled_pairing_pivots (G X Y b m M Z : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (hm : Γ ⊢[PRAAx] le one M) (nz : Γ ⊢[PRAAx] nonzero (determinant Z m))
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode M) Z m m) (pairing G X Y b m) m m) :
    Γ ⊢[PRAAx] positivePivots (metricGram G Y b m) m := by
  let L := matMul (transpose X b m) G m b b
  let t := reciprocal (natCode M)
  have inv := multiply_reciprocal_left _ (positive_nonzero (positive_natCode_of_pos M hm))
  refine pivots_of_invertible_product G (scaleMat t L m b) Y b m Z sg pg nz ?_
  refine matEq_trans (scaleMat_mul_right t L Y m b m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl t) (matEq_symm eq)) ?_)
  exact matEq_trans (scaleMat_scaleMat t (natCode M) Z m m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq inv) (matEq_refl Z m m)) (scaleMat_one Z m m))

#print axioms pairing_pivots
#print axioms scaled_pairing_pivots

end LeanProofs.IPRA.Analysis.RationalMetricPairing
