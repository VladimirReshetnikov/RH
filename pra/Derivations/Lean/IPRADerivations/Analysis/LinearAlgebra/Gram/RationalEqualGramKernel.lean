import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Equal Gram matrices have the same column relations

Use positivity only on the family whose vanishing is to be proved.
The two metrics and their dimensions may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat matMul_zero_right)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalBasis (colVec colVec_at metricGram_diag_eq_quadForm quadForm_zero_iff_vecZero)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open private matEq_zeroMat_of_vecZero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H A B X a b k m i j : PTm n}

private theorem entry_zero (sg : Γ ⊢[PRAAx] symmetric G a)
    (pg : Γ ⊢[PRAAx] positivePivots G a)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G A a k) (zeroMat k k) k k)
    (hi : Γ ⊢[PRAAx] lt i a) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) (cell (zeroMat a k) i j) := by
  have diag := rationalEq_trans (rationalEq_symm (metricGram_diag_eq_quadForm G A a k j hj))
    (rationalEq_trans (matEq_at eq hj hj) (rationalEq_of_eq (zeroMat_at _ _ _ _ hj hj)))
  have col := matEq_zeroMat_of_vecZero ((quadForm_zero_iff_vecZero G (colVec A a j) a sg pg).iffMp diag)
  have ho : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact rationalEq_trans (rationalEq_of_eq (colVec_at A a j i hi).eqSymm)
    (rationalEq_trans (matEq_at col hi ho)
      (rationalEq_of_eq ((zeroMat_at _ _ _ _ hi ho).eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm)))

theorem zero_of_gram (sg : Γ ⊢[PRAAx] symmetric G a)
    (pg : Γ ⊢[PRAAx] positivePivots G a)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G A a k) (zeroMat k k) k k) :
    Γ ⊢[PRAAx] matEq A (zeroMat a k) a k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [sg,pg,eq] using [subst_symmetric,subst_positivePivots,subst_cell,
    subst_rationalEq,subst_matEq,subst_metricGram,subst_zeroMat]
  exact entry_zero sg pg eq hi hj

theorem zero_of_equal_gram (sg : Γ ⊢[PRAAx] symmetric G a)
    (pg : Γ ⊢[PRAAx] positivePivots G a)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G A a k) (metricGram H B b k) k k)
    (nil : Γ ⊢[PRAAx] matEq B (zeroMat b k) b k) :
    Γ ⊢[PRAAx] matEq A (zeroMat a k) a k :=
  zero_of_gram sg pg (matEq_trans eq (matEq_trans (matMul_congr_right _ k b k nil)
    (matMul_zero_right _ _ _ _)))

theorem kernel_of_equal_gram (sg : Γ ⊢[PRAAx] symmetric G a)
    (pg : Γ ⊢[PRAAx] positivePivots G a)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G A a k) (metricGram H B b k) k k)
    (nil : Γ ⊢[PRAAx] matEq (matMul B X b k m) (zeroMat b m) b m) :
    Γ ⊢[PRAAx] matEq (matMul A X a k m) (zeroMat a m) a m :=
  zero_of_equal_gram sg pg (matEq_trans (metricGram_right_factor G A X a k m)
    (matEq_trans (metricGram_congr_matEq eq (matEq_refl X k m))
      (matEq_symm (metricGram_right_factor H B X b k m)))) nil

#print axioms zero_of_gram
#print axioms zero_of_equal_gram
#print axioms kernel_of_equal_gram

end LeanProofs.IPRA.Analysis.RationalMetricPairing
