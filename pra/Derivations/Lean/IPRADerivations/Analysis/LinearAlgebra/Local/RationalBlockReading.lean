import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationTranslation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockPrecision

/-! # Reading coefficients from an integral column of square blocks

Repeat a coefficient block along a diagonal. Its evaluation is a
scalar matrix and the scalar is locally integral. A common scale may
be applied to the entire column before extracting any block. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 17600

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockSchur (blk blk_scaleMat)
open RationalDeterminantPrimeIntegral (integral)
open RationalKroneckerProduct (integralRect_matKron matKron_congr_matEq matKron_scale_right)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scalarMat scaleMat_eq_mul_left)
open RationalMatrixValuation (integralRect_blk)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L C d j : PTm n}

theorem integral_blockMetric_blk (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ic : Γ ⊢[PRAAx] integralRect p C (d*h) (one*h)) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] integralRect p (blockMetric (blk C j zero h) m h) (m*h) (m*h) :=
  integralRect_matKron _ _ _ _ _ _ _ hp (integralRect_identityMat p m hp)
    (integralRect_blk ic hj Order.zero_lt_one)

theorem integral_scalarEvaluation_blk (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (ic : Γ ⊢[PRAAx] integralRect p C (d*h) (one*h)) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] integral p (scalarEvaluation h u L (blk C j zero h)) := by
  have z := integralRect_blk ic hj Order.zero_lt_one
  have left := integralRect_matMul _ _ _ _ _ _ hp row.andE₂.andE₁ z
  exact integralRect_at (integralRect_matMul _ _ _ _ _ _ hp left row.andE₁)
    Order.zero_lt_one Order.zero_lt_one

theorem evaluation_blockMetric (m h u L Z : PTm n) :
    Γ ⊢[PRAAx] matEq (rationalEvaluation m h u L (blockMetric Z m h))
      (scalarMat (scalarEvaluation h u L Z) m) m m :=
  ipra_chain matEq_trans [evaluation_blockShift m h u L Z,scaleMat_eq_mul_left _ _ _ _,
    matMul_id_right _ _ _]

theorem blockMetric_blk_scaleMat (s C m h : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] matEq (blockMetric (blk (scaleMat s C (d*h) (one*h)) j zero h) m h)
      (scaleMat s (blockMetric (blk C j zero h) m h) (m*h) (m*h)) (m*h) (m*h) :=
  matEq_trans (matKron_congr_matEq (matEq_refl (identityMat m) m m)
    (blk_scaleMat s C d one h j zero hj Order.zero_lt_one))
    (matKron_scale_right s (identityMat m) (blk C j zero h) m m h h)

#print axioms integral_blockMetric_blk
#print axioms integral_scalarEvaluation_blk
#print axioms evaluation_blockMetric
#print axioms blockMetric_blk_scaleMat

end LeanProofs.IPRA.Analysis.RationalSplitColumn
