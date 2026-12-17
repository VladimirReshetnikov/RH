import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Two orthogonal components in a Gram calculation

The two cross matrices need only sum to zero. They may be
nonzero when the two families differ by a complex structure.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_commutative)
open RationalBlockTriangular (matAdd matNeg matAdd_congr_matEq matAdd_assoc matAdd_zero_left
  matAdd_neg_cancel matNeg_congr_matEq)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalLiftChainExchange (matMul_congr_matEq metricGram_scale_basis)
open RationalLocalExceptional (matMul_add_left matMul_add_right scaleMat_neg)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat
  scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram transpose_matAdd transpose_scaleMat)
open RationalMetricGraph (natural_sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y T J b h : PTm n}

theorem gram_add_cancel
    (skew : Γ ⊢[PRAAx] matEq (cross T Y X b h h) (matNeg (cross T X Y b h h) h h) h h) :
    Γ ⊢[PRAAx] matEq (metricGram T (matAdd X Y b h) b h)
      (matAdd (metricGram T X b h) (metricGram T Y b h) h h) h h := by
  let U := matMul (transpose X b h) T h b b
  let V := matMul (transpose Y b h) T h b b
  let A := metricGram T X b h
  let B := cross T X Y b h h
  let C := metricGram T Y b h
  have row := matEq_trans (matMul_congr_left (Γ := Γ) T h b b (transpose_matAdd X Y b h))
    (matMul_add_left _ _ T h b b)
  have split := matEq_trans (matMul_congr_left (matAdd X Y b h) h b h row)
    (matMul_add_left U V _ h b h)
  have second := matEq_trans (matMul_add_right V X Y h b h)
    (matAdd_congr_matEq skew (matEq_refl C h h))
  have both := matEq_trans split (matAdd_congr_matEq (matMul_add_right U X Y h b h) second)
  refine matEq_trans both (matEq_trans (matAdd_assoc A B _ h h) ?_)
  refine matAdd_congr_matEq (matEq_refl A h h) ?_
  exact matEq_trans (matEq_symm (matAdd_assoc B (matNeg B h h) C h h))
    (matEq_trans (matAdd_congr_matEq (matAdd_neg_cancel B h h) (matEq_refl C h h))
      (matAdd_zero_left C h h))

theorem cross_scale (T X Y b h a c : PTm n) :
    Γ ⊢[PRAAx] matEq (cross T (scaleMat a X b h) (scaleMat c Y b h) b h h)
      (scaleMat (RationalArithmetic.multiply a c) (cross T X Y b h h) h h) h h := by
  let U := matMul (transpose X b h) T h b b
  have row := matEq_trans (matMul_congr_left (Γ := Γ) T h b b (transpose_scaleMat a X b h))
    (scaleMat_mul_right a _ T h b b)
  refine matEq_trans (matMul_congr_left _ h b h row) ?_
  refine matEq_trans (scaleMat_mul_right a U _ h b h) ?_
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl a) (scaleMat_mul_left c U Y h b h))
    (scaleMat_scaleMat a c _ h h)

theorem gram_two_squares (x y : PTm n)
    (first : Γ ⊢[PRAAx] matEq (metricGram T X b h) J h h)
    (second : Γ ⊢[PRAAx] matEq (metricGram T Y b h) J h h)
    (skew : Γ ⊢[PRAAx] matEq (cross T Y X b h h) (matNeg (cross T X Y b h h) h h) h h) :
    let U := scaleMat (natCode x) X b h
    let V := scaleMat (natCode y) Y b h
    Γ ⊢[PRAAx] matEq (metricGram T (matAdd U V b h) b h) (scaleMat (natCode (x*x+y*y)) J h h) h h := by
  intro U V
  have swap := matEq_trans (cross_scale (Γ := Γ) T Y X b h (natCode y) (natCode x))
    (scaleMat_congr_matEq (rationalEq_of_eq (multiply_commutative _ _)) skew)
  have mix := matEq_trans swap (matEq_trans (scaleMat_neg _ _ h h)
    (matNeg_congr_matEq (matEq_symm (cross_scale T X Y b h (natCode x) (natCode y)))))
  have left := matEq_trans (metricGram_scale_basis T (natCode x) X b h)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply x x)) first)
  have right := matEq_trans (metricGram_scale_basis T (natCode y) Y b h)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply y y)) second)
  exact matEq_trans (gram_add_cancel mix) (matEq_trans (matAdd_congr_matEq left right)
    (matEq_symm (natural_sum_scale J (x*x) (y*y) h h)))

#print axioms gram_two_squares

end LeanProofs.IPRA.Analysis.RationalBorderMetric
