import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Correcting a column family in a block metric

For D = Pᵀ J V take S = −C⁻¹ D. The cross term D + C S vanishes,
and the contribution of S to the Gram matrix is Dᵀ C⁻¹ D. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalBlockTriangular (matNeg subst_matNeg matNeg_congr_matEq zeroMat matAdd
  matAdd_congr_matEq matAdd_neg_cancel)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram transpose_matNeg)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right symmetric_to_matEq_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (J C P V b q m : PTm n) :=
  matNeg (matMul (ratInv C q) (cross J P V b q m) q q m) q m

ipra_subst correction [subst_matNeg,subst_matMul,subst_ratInv,subst_cross]

theorem correction_image (J C P V b q m : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant C q)) :
    Γ ⊢[PRAAx] matEq (matMul C (correction J C P V b q m) q q m)
      (matNeg (cross J P V b q m) q m) q m := by
  let D := cross J P V b q m
  have inv := matEq_trans (matEq_symm (matMul_assoc C (ratInv C q) D q q q m))
    (matEq_trans (matMul_congr_left D q q m (ratInv_mul_right C q nz)) (matMul_id_left D q m))
  exact matEq_trans (matMul_neg_right _ _ q q m) (matNeg_congr_matEq inv)

theorem correction_cancel (J C P V b q m : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant C q)) :
    Γ ⊢[PRAAx] matEq (matAdd (cross J P V b q m)
      (matMul C (correction J C P V b q m) q q m) q m) (zeroMat q m) q m :=
  matEq_trans (matAdd_congr_matEq (matEq_refl _ q m) (correction_image J C P V b q m nz))
    (matAdd_neg_cancel _ q m)

private theorem neg_product (A B r s t : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matNeg A r s) (matNeg B s t) r s t) (matMul A B r s t) r t :=
  matEq_trans (matMul_neg_left A _ r s t)
    (matEq_trans (matNeg_congr_matEq (matMul_neg_right A B r s t))
      (matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel _ r t))))

theorem correction_term (J C P V b q m : PTm n)
    (sc : Γ ⊢[PRAAx] symmetric C q) (nz : Γ ⊢[PRAAx] nonzero (determinant C q)) :
    Γ ⊢[PRAAx] matEq (metricGram C (correction J C P V b q m) q m)
      (metricGram (ratInv C q) (cross J P V b q m) q m) m m := by
  let D := cross J P V b q m
  let S := correction J C P V b q m
  have flip := matEq_trans (transpose_matMul (Γ := Γ) C S q q m)
    (matMul_congr_right _ m q q (symmetric_to_matEq_transpose sc))
  have adj := matEq_trans (matEq_symm flip)
    (matEq_trans (transpose_congr_matEq (correction_image J C P V b q m nz)) (transpose_matNeg D q m))
  exact matEq_trans (matMul_congr_left S m q m adj)
    (matEq_trans (neg_product (transpose D q m) _ m q m)
      (matEq_symm (matMul_assoc _ (ratInv C q) D m q q m)))

theorem correction_gram (J C P V b q m : PTm n)
    (sc : Γ ⊢[PRAAx] symmetric C q) (nz : Γ ⊢[PRAAx] nonzero (determinant C q)) :
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat J C b q)
      (vcatMat V (correction J C P V b q m) b q m) (b+q) m)
      (matAdd (metricGram J V b m) (metricGram (ratInv C q) (cross J P V b q m) q m) m m) m m :=
  matEq_trans (cross_vcat J C V _ V _ b q m m)
    (matAdd_congr_matEq (matEq_refl _ m m) (correction_term J C P V b q m sc nz))

#print axioms correction_cancel
#print axioms correction_gram

end LeanProofs.IPRA.Analysis.RationalBorderMetric
