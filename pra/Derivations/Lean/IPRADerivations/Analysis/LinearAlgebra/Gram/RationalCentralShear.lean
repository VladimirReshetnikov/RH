import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSolution

/-! # A level shear supported on the isotropic blocks -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq
  subst_matAdd)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel
  matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matAdd transpose_matSub
  metricGram subst_metricGram)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {M : PTm n}
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_vcatMat matMul_zero_right matMul_zero_left
  matAdd_zero_right)
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalLocalInversion (scaleMat_eq_mul_left)
open RationalMetricPairing (shiftLift subst_shiftLift)

open RationalSkew (skew subst_skew)

def centre (C M p b : PTm n) :=
  let s := natCode M
  shear (scaleMat s (zeroMat p b) p b) (scaleMat s C p p)
    (scaleMat s (zeroMat b p) b p) p b

ipra_subst centre [subst_natCode,subst_shear,subst_scaleMat,subst_zeroMat]

theorem scale_empty (s p b : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (zeroMat p b) p b) (zeroMat p b) p b :=
  matEq_trans (scaleMat_eq_mul_left _ _ p b) (matMul_zero_right p p b _)

#print axioms scale_empty

end LeanProofs.IPRA.Analysis.RationalSplitColumn
