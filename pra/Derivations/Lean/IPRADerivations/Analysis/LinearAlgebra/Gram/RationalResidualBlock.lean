import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Orthogonal residual of one rational column block against another

The normal equations use only invertibility of the first Gram matrix.
Reconstruction holds even when that matrix is singular. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalResidualBlock

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (zeroMat matAdd matAdd_comm)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricGram_symmetric
  matSub subst_matSub matAdd_sub_cancel matMul_sub_right matSub_congr_matEq matSub_self)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (H X Y b p q : PTm n) :=
  matMul (ratInv (metricGram H X b p) p)
    (matMul (matMul (transpose X b p) H p b b) Y p b q) p p q

def residual (H X Y b p q : PTm n) :=
  matSub Y (matMul X (coefficients H X Y b p q) b p q) b q

ipra_subst coefficients [subst_matMul,subst_ratInv,subst_metricGram,subst_transpose]
ipra_subst residual [subst_matSub,subst_matMul]

theorem reconstruction (H X Y b p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul X (coefficients H X Y b p q) b p q)
      (residual H X Y b p q) b q) Y b q :=
  matEq_trans (matAdd_comm _ _ b q) (matAdd_sub_cancel _ _ b q)

theorem normal_equations (H X Y b p q : PTm n)
    (inv : Γ ⊢[PRAAx] nonzero (determinant (metricGram H X b p) p)) :
    Γ ⊢[PRAAx] matEq (matMul (metricGram H X b p) (coefficients H X Y b p q) p p q)
      (matMul (matMul (transpose X b p) H p b b) Y p b q) p q := by
  let D := matMul (matMul (transpose X b p) H p b b) Y p b q
  refine matEq_trans (matEq_symm (matMul_assoc _ _ D p p p q)) ?_
  exact matEq_trans (matMul_congr_left D p p q (ratInv_mul_right _ _ inv)) (matMul_id_left D p q)

theorem residual_orthogonal (H X Y b p q : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b)
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram H X b p) p) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X b p) H p b b)
      (residual H X Y b p q) p b q) (zeroMat p q) p q := by
  have inv := symmetric_positive_nonzero _ _ (metricGram_symmetric H X b p sh) pos
  have proj := matEq_trans (matEq_symm (matMul_assoc _ X _ p b p q))
    (normal_equations H X Y b p q inv)
  exact matEq_trans (matMul_sub_right _ _ _ p b q)
    (matEq_trans (matSub_congr_matEq (matEq_refl _ p q) proj) (matSub_self _ p q))

#print axioms residual_orthogonal
#print axioms reconstruction

end LeanProofs.IPRA.Analysis.RationalResidualBlock
