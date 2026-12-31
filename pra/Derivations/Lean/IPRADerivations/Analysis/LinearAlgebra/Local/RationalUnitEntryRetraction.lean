import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # An integral left inverse for a column containing a one -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Order (zero_lt_one)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (subMat subMat_at)
open RationalGaussianEmbedding (scalarOne)
open RationalLocalDefect (integralRect_subMat matMul_subMat_rows matEq_subMat)
open RationalMatrixAlgebra
open RationalSingleBlock (one_by_one)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S i j h : PTm n}

theorem entry_retraction (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j h) (unit : Γ ⊢[PRAAx] rationalEq (cell S i j) scalarOne) :
    ∃ D : PTm n, Γ ⊢[PRAAx] integralRect p D one h ⋏
      matEq (matMul D (matMul S (stdCol h j) h h one) one h one) (identityMat one) one one := by
  have fit : Γ ⊢[PRAAx] le (i + one) h := le_congr (succ_eq_add_one i) (.eqRefl h) hi
  refine ⟨subMat (identityMat h) i zero one h, .andI ?_ ?_⟩
  · exact integralRect_subMat _ _ _ _ _ _ _ _ fit (Order.le_of_eq (zero_add h))
      (integralRect_identityMat p h hp)
  · have col := matEq_trans (matMul_id_left _ _ _) (matMul_stdCol S h h j hj)
    refine matEq_trans (matMul_subMat_rows (identityMat h) _ _ _ _ _ _ fit)
      (matEq_trans (matEq_subMat fit (Order.le_of_eq (zero_add one)) col) ?_)
    refine one_by_one (rationalEq_of_lookups ?_
      (identityMat_diag one zero zero zero_lt_one zero_lt_one (.eqRefl _)) unit)
    exact (subMat_at (colOfMat S j h) i zero one one zero zero zero_lt_one zero_lt_one).eqTrans
      ((cell_congr (.eqRefl _) (add_zero i) (add_zero zero)).eqTrans (colOfMat_at S j h i hi))

#print axioms entry_retraction

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
