import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi

/-! # Stabilization of an arbitrary matrix border preserves absolute determinant -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat shiftPermMat)
open RationalBlockTriangular (zeroMat transpose_shiftPermMat shiftPerm_inv_left)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_of_eq
  rationalEq_multiply_congr multiply_one_left rationalEq_recode)
open RationalLocalJacobi (det_wide_gram_matrix)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalDeterminant (abs_det)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J U D W P b k p q : PTm n}

def stabilize (U D W b k p : PTm n) :=
  hcatMat (hcatMat U D b k k) W b (k+k) p

theorem stabilized_abs (C : PTm n) (sj : Γ ⊢[PRAAx] symmetric J b)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (ud : Γ ⊢[PRAAx] matEq (cross J U D b k k) (identityMat k) k k)
    (uw : Γ ⊢[PRAAx] matEq (cross J U W b k p) (zeroMat k p) k p)
    (up : Γ ⊢[PRAAx] matEq (cross J U P b k q) (zeroMat k q) k q) :
    let a := k+k+p
    Γ ⊢[PRAAx] rationalEq
      (scalarAbs (determinant (bordered J C (stabilize U D W b k p) P b a q) (a+q)))
      (scalarAbs (determinant (bordered J C W P b p q) (p+q))) := by
  have det := det_wide_gram_matrix J U D W P C b k p q (symmetric_to_matEq_transpose sj) uu ud uw up
  have unit := abs_det (Γ := Γ) (shiftPermMat k k) (k+k)
    (matEq_trans (matMul_congr_left _ _ _ _ (transpose_shiftPermMat k k)) (shiftPerm_inv_left k k))
  refine rationalEq_symm (rationalEq_trans (abs_congr (rationalEq_symm det))
    (rationalEq_trans (abs_mul _ _) ?_))
  exact rationalEq_trans (rationalEq_multiply_congr unit (rationalEq_refl _))
    (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))

#print axioms det_wide_gram_matrix
#print axioms stabilized_abs

end LeanProofs.IPRA.Analysis.RationalBorderMetric
