import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianIntegerTable
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-! A rational map applied to the integer reading of a Gaussian table
computes the original Gaussian product after embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalIntegerTable

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed)
open RationalMatrixAlgebra (matMul matMul_cell_embedding)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Z b k s i j : PTm n}

theorem product_cell (F : PTm n) (h : Γ ⊢[PRAAx] integralCells Z k s)
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] embed (cell (matMul F (lift Z k s) b k s) i j) ≐
      cell (rightMap (matrix F b k) Z b k s) i j := by
  refine (matMul_cell_embedding _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [h,hj] using [subst_scalarData,subst_matrix,subst_lift,subst_integralCells]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (embedded h ht hj)).eqTrans
      ((qmul_recode_right _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

#print axioms product_cell

end LeanProofs.IPRA.Analysis.RationalIntegerTable
