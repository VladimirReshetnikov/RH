import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianIntegerTable
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankKernelComparison

/-! The rational reading of an integral Gaussian table has the
same transpose kernel after embedding, even for noncanonical inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.Analysis.RationalIntegerTable

open_ipra
open GaussianRationalRankKernelComparison (rank_eq_of_same_kernel null_iff_of_row_dots rowDotsAgree)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (rowDot dot_body_at subst_dotData)
open GaussianRationalRowIndependence (transpose transpose_lookup transpose_shape subst_transpose)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalFullRankSolver (fullColumns)
open RationalGaussianEmbedding (embed_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup matrix_shape subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Z b k : PTm n}

theorem transpose_dots (v : PTm n) (h : Γ ⊢[PRAAx] integralCells Z b k) :
    Γ ⊢[PRAAx] rowDotsAgree (matrix (transpose (lift Z b k) b k) k b) (transpose Z b k) k b v := by
  unfold rowDotsAgree
  ipra_enter [hj] with [h] using [subst_integralCells,subst_matrix,subst_lift,subst_transpose]
  unfold rowDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [h,hj] using [subst_integralCells,subst_matrix,subst_lift,subst_transpose,subst_dotData]
  have e := (matrix_lookup _ _ _ _ _ hj hi).eqTrans
    ((embed_congr (transpose_lookup _ _ _ _ _ hj hi)).eqTrans
      ((matrix_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans (embedded h hi hj)))
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    ((qmul_recode_left _ _).eqTrans ((qmul_congr (transpose_lookup _ _ _ _ _ hj hi).eqSymm
      (.eqRefl _)).eqTrans (dot_body_at _ _ _ _).eqSymm)))

theorem transpose_rank (h : Γ ⊢[PRAAx] integralCells Z b k) :
    Γ ⊢[PRAAx] rank (matrix (transpose (lift Z b k) b k) k b) k b ≐ rank (transpose Z b k) k b := by
  refine rank_eq_of_same_kernel _ _ _ _ _ (matrix_shape _ _ _) (transpose_shape _ _ _) ?_
  ipra_enter with [h] using [subst_integralCells,subst_lift,subst_matrix,subst_transpose]
  exact null_iff_of_row_dots _ _ _ _ _ (transpose_dots _ h)

theorem spans (h : Γ ⊢[PRAAx] integralCells Z b k)
    (r : Γ ⊢[PRAAx] rank (transpose Z b k) k b ≐ b) :
    Γ ⊢[PRAAx] fullColumns (transpose (lift Z b k) b k) k b :=
  (transpose_rank h).eqTrans r

#print axioms transpose_rank
#print axioms spans

end LeanProofs.IPRA.Analysis.RationalIntegerTable
