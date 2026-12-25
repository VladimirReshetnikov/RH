import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowSeparation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowTransfer

/-! # Transport of normalized eigenrows

If TJ = JC and Ju = X, right multiplication by J takes a row for
T normalized on X to a row for C normalized on u. The map may be
rectangular, and no inverse is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockMatrices (subMat_at)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalInversion (scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalNormalForm (subst_wellFormed)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k T C X u m d J L a H M i : PTm n}

theorem unitEigenrow_mul (hq : Γ ⊢[PRAAx] prime q)
    (ij : Γ ⊢[PRAAx] integralRect q J m d)
    (law : Γ ⊢[PRAAx] matEq (matMul T J m m d) (matMul J C m d d) m d)
    (read : Γ ⊢[PRAAx] matEq (matMul J u m d one) X m one)
    (row : Γ ⊢[PRAAx] unitEigenrow q k T X m L a) :
    Γ ⊢[PRAAx] unitEigenrow q k C u d (matMul L J one m d) a := by
  refine .andI (integralRect_matMul _ _ _ _ _ _ hq row.andE₁ ij) (.andI ?_ ?_)
  · refine transAt hq (eqAt hq ?_) (transAt hq (rightAt hq row.andE₂.andE₁ ij)
      (eqAt hq (scaleMat_mul_right (natCode a) L J one m d)))
    exact ipra_chain matEq_trans [
      matMul_assoc L J C one m d d,
      matMul_congr_right L one m d (matEq_symm law),
      matEq_symm (matMul_assoc L T J one m m d)]
  · exact transAt hq (eqAt hq (matEq_trans (matMul_assoc L J u one m d one)
      (matMul_congr_right L one m one read))) row.andE₂.andE₂

theorem wellFormed_nextRow (h : Γ ⊢[PRAAx] wellFormedRect H M d)
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] wellFormedRect (nextRow H i d) one d := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hz,hj] with [h,hi] using
    [subst_wellFormedRect,subst_wellFormed,subst_cell,subst_nextRow]
  ipra_scope [z,j] sh _
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_wellFormed,subst_cell]
  exact wellFormed_congr ((subMat_at (sh H) (sh i) zero one (sh d) zero j (le_refl one) hj).eqTrans
    (cell_congr (.eqRefl _) (add_zero _) (zero_add _))) (wellFormedRect_at h hi hj)

theorem unitEigenrow_product_row (hq : Γ ⊢[PRAAx] prime q) (hi : Γ ⊢[PRAAx] lt i M)
    (ij : Γ ⊢[PRAAx] integralRect q J m d)
    (law : Γ ⊢[PRAAx] matEq (matMul T J m m d) (matMul J C m d d) m d)
    (read : Γ ⊢[PRAAx] matEq (matMul J u m d one) X m one)
    (row : Γ ⊢[PRAAx] unitEigenrow q k T X m (nextRow H i m) a) :
    Γ ⊢[PRAAx] unitEigenrow q k C u d (nextRow (matMul H J M m d) i d) a := by
  have eq := matEq_symm (nextRow_mul H J m d hi)
  have h := unitEigenrow_mul hq ij law read row
  exact unitEigenrow_congr hq (integralRect_congr_matEq _ _ _ _ _ hq
    (wellFormed_nextRow (wellFormedRect_matMul _ _ _ _ _) hi) eq h.andE₁) eq h

#print axioms unitEigenrow_mul
#print axioms wellFormed_nextRow
#print axioms unitEigenrow_product_row

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
