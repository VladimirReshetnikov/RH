import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramPullback
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Squared column lengths for a weighted selector

Each column of the transposed row selector has exactly one unit entry.
The selected indices may repeat. Moving both cross terms to the left
makes the same estimate apply at a fixed point of the selector.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalPermutationSum (boundedRange range_at)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArgmin (rationalEq rationalLE rationalLE_congr rationalEq_congr reflexive)
open RationalArithmetic (add multiply)
open RationalBlockTriangular (matAdd matAdd_at)
open RationalDeterminantGramMatrix (gramMatrix)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_trans rationalEq_add_congr
  rationalEq_add_zero_left rationalEq_multiply_congr rationalEq_multiply_one_right)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalGramPullback (gramMatrix_eq_metricGram)
open RationalMatrixAlgebra (identityMat subst_identityMat identityMat_diag identityMat_off matEq
  matEq_at matMul)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at)
open RationalMatrixTraceAndProjectors (metricGram matSub subst_matSub)
open RationalOrderLaws (sq_nonneg product_nonneg rationalLE_add_nonneg rationalLE_of_add_nonneg
  rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm 2} {N x z i : PTm n}

/-- The factor whose column j is eⱼ − z eₚ₍ⱼ₎. -/
def eulerFactor (p : PTm 2) (N x z : PTm n) :=
  matSub (identityMat N) (scaleMat z (transpose (matrix p N x) N N) N N) N N

ipra_subst eulerFactor [subst_matSub, subst_identityMat, subst_scaleMat, subst_transpose, subst_matrix]

/-- The expansion holds for every square U. -/
theorem gram_expansion (U N z : PTm n) :
    let V := transpose U N N
    let Y := matSub (identityMat N) (scaleMat z V N N) N N
    Γ ⊢[PRAAx] matEq
      (matAdd (gramMatrix (identityMat N) Y N) (scaleMat z (matAdd U V N N) N N) N N)
      (matAdd (identityMat N) (scaleMat z (scaleMat z (matMul U V N N N) N N) N N) N N) N N := by
  intro V Y
  rw [gramMatrix_eq_metricGram]
  dsimp only [metricGram, Y, V]
  ipra_mat_expr

theorem selector_square_diagonal (range : Γ ⊢[PRAAx] boundedRange p N x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let U := matrix p N x
    Γ ⊢[PRAAx] rationalEq (cell (matMul U (transpose U N N) N N N) i i) scalarOne := by
  intro U
  have hp := range_at p N x i range hi
  refine rationalEq_trans (mul_at (transpose U N N) range hi hi) (rationalEq_of_eq ?_)
  exact (transpose_lookup _ _ _ _ _ hp hi).eqTrans
    ((matrix_at p x hi hp).eqTrans (identityMat_diag N _ _ hp hp (.eqRefl _)))

theorem selector_diagonal_nonnegative (range : Γ ⊢[PRAAx] boundedRange p N x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE scalarZero (cell (matrix p N x) i i) := by
  have hp := range_at p N x i range hi
  refine rationalLE_congr (.eqRefl _) (matrix_at p x hi hi).eqSymm ?_
  ipra_cases (eq_or_ne (inst2 p i x) i) as [eq,ne] with [hi,hp]
  · exact rationalLE_congr (.eqRefl _) (identityMat_diag _ _ _ hp hi eq).eqSymm
      (rationalLE_of_rationalEq_right (rationalEq_multiply_one_right _) (sq_nonneg scalarOne))
  · exact rationalLE_congr (.eqRefl _) (identityMat_off _ _ _ hp hi ne).eqSymm (reflexive _)

theorem euler_diagonal (range : Γ ⊢[PRAAx] boundedRange p N x)
    (hz : Γ ⊢[PRAAx] rationalLE scalarZero z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (cell (gramMatrix (identityMat N) (eulerFactor p N x z) N) i i)
      (add scalarOne (multiply z z)) := by
  let U := matrix p N x
  let V := transpose U N N
  let R := matMul U V N N N
  let G := gramMatrix (identityMat N) (eulerFactor p N x z) N
  let C := scaleMat z (matAdd U V N N) N N
  let D := scaleMat z (scaleMat z R N N) N N
  have crossTerm : Γ ⊢[PRAAx] rationalLE scalarZero (cell C i i) := by
    have a := selector_diagonal_nonnegative range hi
    have b := rationalLE_congr (.eqRefl _) (transpose_lookup U N N i i hi hi).eqSymm a
    have s := rationalLE_of_rationalEq_left (rationalEq_add_zero_left _) (rationalLE_add_nonneg a b)
    exact rationalLE_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hi).eqSymm
      (product_nonneg hz (rationalLE_congr (.eqRefl _) (matAdd_at U V N N i i hi hi).eqSymm s))
  have square : Γ ⊢[PRAAx] rationalEq (cell D i i) (multiply z z) := by
    have e := selector_square_diagonal range hi
    have f := rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl z) e)
      (rationalEq_multiply_one_right z)
    exact rationalEq_congr (scaleMat_at z _ N N i i hi hi).eqSymm (.eqRefl _)
      (rationalEq_multiply_congr (rationalEq_refl z)
        (rationalEq_congr (scaleMat_at z R N N i i hi hi).eqSymm (.eqRefl _) f))
  exact rationalLE_of_add_nonneg crossTerm (rationalEq_trans
    (rationalEq_congr (matAdd_at G C N N i i hi hi) (matAdd_at (identityMat N) D N N i i hi hi)
      (matEq_at (gram_expansion U N z) hi hi))
    (rationalEq_add_congr (rationalEq_of_eq (identityMat_diag N i i hi hi (.eqRefl _))) square))

#print axioms gram_expansion
#print axioms selector_square_diagonal
#print axioms selector_diagonal_nonnegative
#print axioms euler_diagonal

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
