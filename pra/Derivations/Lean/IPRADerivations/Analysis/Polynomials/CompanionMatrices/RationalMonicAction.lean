import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareComposition
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicIteration

/-! Read multiplication by a monic remainder in the original power
basis. On the nose, one additional remainder step acts by matrix
composition, and the initial scalar acts by a diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianMonicNormMultiplication (product_remainder_matrix_cell)
open GaussianMonicProductMatrixOrbit (sourceMatrix subst_sourceMatrix)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMatrixFiniteSums (product_lookup)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianScalarDiagonalDeterminant (diagonal)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicConstantNorm (constant_matrix_cell)
open RationalMonicConvolutionNorm (compare_remainder_cells)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalSquareComposition (same sameRow mul)
open RationalMonicIteration (iterate subst_iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def action (F G m : PTm n) :=
  sourceMatrix (matrix F m one) (matrix G m one) m zero zero (embed scalarZero)
ipra_subst action

private theorem step_cell (F G H m i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (action F (productRemainder F G H m) m) i j ≐
      cell (mul (action F G m) (action F H m) m) i j := by
  have eq := compare_remainder_cells F G H m i j hm len hf hi hj
  ipra_rw [(Common.pos_of_one_le hm).eqSymm] at eq
  have cell := product_remainder_matrix_cell (matrix F m one) (matrix G m one) (matrix H m one)
    m zero zero zero (embed scalarZero) i j hm (embedded_row_shape F m zero)
      (embedded_row_shape G m zero) (embedded_row_shape H m zero) hi hj
  exact eq.eqTrans (cell.eqTrans ((product_lookup _ _ _ _ _ hi hj).eqTrans
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))

theorem product (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] same (action F (productRemainder F G H m) m) (mul (action F G m) (action F H m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [hm,len,hf] using [subst_length,subst_rowShape,subst_productRemainder]
  exact step_cell _ _ _ _ _ _ hm len hf hi hj

def power (F G m x j : PTm n) := action F (iterate F G m x j) m
ipra_subst power

theorem advance (F G m x j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] same (power F G m x (succ j)) (mul (power F G m x j) (action F G m) m) m := by
  unfold power
  ipra_rw [RationalMonicIteration.advance F G m x j]
  exact product _ _ _ _ hm len hf

private theorem constant_cell (F m x i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (action F (RationalMonicConstant.constant x m) m) i j ≐
      cell (diagonal (embed x) m m) i j :=
  constant_matrix_cell _ _ _ _ _ _ _ hm (embedded_row_shape _ _ _) (embedded_row_shape _ _ _)
    (RationalMonicConstant.evaluation x m) hi hj

theorem start (F G m x : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (power F G m x zero) (diagonal (embed x) m m) m := by
  unfold power
  ipra_rw [RationalMonicIteration.start F G m x]
  unfold same sameRow
  ipra_enter [hi,hj] with [hm]
  exact constant_cell _ _ _ _ _ hm hi hj

#print axioms advance
#print axioms start

end LeanProofs.IPRA.Analysis.RationalMonicAction
