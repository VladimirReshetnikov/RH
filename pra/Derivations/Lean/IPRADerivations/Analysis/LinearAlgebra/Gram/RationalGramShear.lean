import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Gram determinants under a column shear

Adding combinations of the first p columns to the last q columns preserves
the Gram determinant, even for a rectangular or singular family. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGramShear

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (blockUpperTri determinant_blockUpperTri)
open RationalDivision (multiply_one_left rationalEq_of_eq rationalEq_recode rationalEq_refl
  rationalEq_trans rationalEq_multiply_congr)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftChainExchange (determinant_metricGram_right_factor)
open RationalMatrixAlgebra (identityMat determinant_identityMat matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mul_unit {x y : PTm n} (h : Γ ⊢[PRAAx] rationalEq x scalarOne) :
    Γ ⊢[PRAAx] rationalEq (multiply x y) y :=
  rationalEq_trans (rationalEq_multiply_congr h (rationalEq_refl y))
    (rationalEq_trans (rationalEq_of_eq (multiply_one_left y)) (rationalEq_recode y))

theorem determinant_shear (C p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (determinant (blockUpperTri (identityMat p) C (identityMat q) p q) (p+q)) scalarOne :=
  rationalEq_trans (determinant_blockUpperTri _ _ _ _ _)
    (rationalEq_trans (mul_unit (determinant_identityMat p)) (determinant_identityMat q))

theorem gram_det_one (H W B b r : PTm n) (h : Γ ⊢[PRAAx] rationalEq (determinant B r) scalarOne) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram H (matMul W B b r r) b r) r)
      (determinant (metricGram H W b r) r) :=
  rationalEq_trans (determinant_metricGram_right_factor H W B b r)
    (mul_unit (rationalEq_trans (mul_unit h) h))

theorem gram_shear (H W C b p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (determinant (metricGram H
        (matMul W (blockUpperTri (identityMat p) C (identityMat q) p q) b (p+q) (p+q))
        b (p+q)) (p+q))
      (determinant (metricGram H W b (p+q)) (p+q)) :=
  gram_det_one H W _ b _ (determinant_shear C p q)

#print axioms gram_shear

end LeanProofs.IPRA.Analysis.RationalGramShear
