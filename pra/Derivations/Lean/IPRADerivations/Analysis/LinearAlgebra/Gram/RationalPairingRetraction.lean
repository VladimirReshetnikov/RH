import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

/-! # An invertible pairing from a retraction

If Cᵀ recovers H D from the pairing P and L D = I, then L H⁻¹ Cᵀ is
a left inverse of P. This argument also works with zero columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalDivision (positive_nonzero rationalEq_symm)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open private positive_natCode_of_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonzero_det_of_left_inverse (L A m : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul L A m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant A m) := by
  have oneNZ := positive_nonzero (positive_natCode_of_pos (Γ := Γ) one (le_refl one))
  have unit := nonzero_of_rationalEq oneNZ (determinant_identityMat m)
  have nz := nonzero_of_rationalEq unit (determinant_congr_matEq _ _ _ h)
  have prod := nonzero_of_rationalEq nz (rationalEq_symm (determinant_matMul L A m))
  exact ((nonzero_multiply_iff _ _).iffMp prod).andE₂

theorem retraction_nonzero (H X C D L b m : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (left : Γ ⊢[PRAAx] matEq (matMul L D m b m) (identityMat m) m m)
    (ret : Γ ⊢[PRAAx] matEq (matMul (transpose C m b) (pairing H X D b m) b m m)
      (matMul H D b b m) b m) :
    Γ ⊢[PRAAx] nonzero (determinant (pairing H X D b m) m) := by
  let R := ratInv H b
  let T := transpose C m b
  let P := pairing H X D b m
  have inv := ratInv_mul_left H b (symmetric_positive_nonzero H b sh ph)
  have recover := matEq_trans (matMul_assoc R T P b b m m)
    (matEq_trans (matMul_congr_right R b b m ret)
      (matEq_trans (matEq_symm (matMul_assoc R H D b b b m))
        (matEq_trans (matMul_congr_left D b b m inv) (matMul_id_left D b m))))
  exact nonzero_det_of_left_inverse (matMul L (matMul R T b b m) m b m) P m
    (matEq_trans (matMul_assoc L _ P m b m m)
      (matEq_trans (matMul_congr_right L m b m recover) left))

#print axioms nonzero_det_of_left_inverse
#print axioms retraction_nonzero

end LeanProofs.IPRA.Analysis.RationalMetricPairing
