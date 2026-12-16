import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale

/-! # A determinant square from a half-dimensional isotropic family

Read the rows in the order X,Y and the columns in the order Y,X.
The resulting matrix is block triangular when X is isotropic for H.
Euclidean orthonormality ensures that the two coordinate changes
preserve the absolute determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalPairedBlocks

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat transpose_zeroMat)
open RationalBorderScale (square_abs)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalOrthogonalDeterminant (pairing_abs)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isotropic_minor (H X Y b p N r d q : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b)
    (size : Γ ⊢[PRAAx] p+p ≐ b)
    (xx : Γ ⊢[PRAAx] matEq (matMul (transpose X b p) X p b p) (identityMat p) p p)
    (yy : Γ ⊢[PRAAx] matEq (matMul (transpose Y b p) Y p b p) (identityMat p) p p)
    (xy : Γ ⊢[PRAAx] matEq (matMul (transpose X b p) Y p b p) (zeroMat p p) p p)
    (hx : Γ ⊢[PRAAx] matEq (metricGram H X b p) (zeroMat p p) p p)
    (minor : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (pairing H X Y b p) p))
      (natCode (pw N r*d)))
    (dim : Γ ⊢[PRAAx] q ≐ two*r) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant H b)) (natCode (pw d two*pw N q)) := by
  have flip := matEq_trans (transpose_matMul (Γ := Γ) (transpose X b p) Y p b p)
    (matMul_congr_right _ p b p (transpose_transpose X b p))
  have yx := matEq_trans (matEq_symm flip)
    (matEq_trans (transpose_congr_matEq xy) (transpose_zeroMat p p))
  have change := pairing_abs H (hcatMat X Y b p p) (hcatMat Y X b p p) b (p+p) size
    (orthonormal_join X Y b p p xx yy xy) (orthonormal_join Y X b p p yy xx yx)
  exact rationalEq_trans (rationalEq_symm change)
    (square_abs _ _ N r d q (opposite H X Y b p sh hx) minor dim)

#print axioms isotropic_minor

end LeanProofs.IPRA.Analysis.RationalPairedBlocks
