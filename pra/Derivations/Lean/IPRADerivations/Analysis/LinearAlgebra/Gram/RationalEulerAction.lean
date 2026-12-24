import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectorGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIsometry

/-! # Applying a weighted permutation difference to a rectangular matrix -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (subtract subtract_congr rationalEq_of_eq rationalEq_refl
  rationalEq_trans multiply_rationalEq_congr)
open RationalMatrixAlgebra (matEq matEq_at matMul matMul_congr_left)
open RationalMatrixScaling (scaleMat scaleMat_at)
open RationalMatrixTraceAndProjectors (matSub matSub_at)
open RationalPermutationSum (permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p back : PTm 2} {r k z i j : PTm n}

/-- Column b of the permutation sends its mass to row p(b), so the
correction at row i comes from the row indexed by the inverse of i. -/
theorem euler_mul_at (S t : PTm n) (perm : Γ ⊢[PRAAx] permutes p back r z)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (eulerFactor p r z t) S r r k) i j)
      (subtract (cell S i j) (multiply t (cell S (inst2 back i z) j))) := by
  have expansion : Γ ⊢[PRAAx] matEq (matMul (eulerFactor p r z t) S r r k)
      (matSub S (scaleMat t (matMul (transpose (matrix p r z) r r) S r r k) r k) r k) r k := by
    unfold eulerFactor
    ipra_mat_expr
  have source := rationalEq_trans
    (matEq_at (matMul_congr_left S r r k (transpose_inverse perm)) hi hj)
    (mul_at S perm.andE₂.andE₁ hi hj)
  refine rationalEq_trans (matEq_at expansion hi hj) (rationalEq_of_eq ?_)
  exact (matSub_at S _ r k i j hi hj).eqTrans (subtract_congr (.eqRefl _)
    ((scaleMat_at t _ r k i j hi hj).eqTrans (multiply_rationalEq_congr (rationalEq_refl t) source)))

#print axioms euler_mul_at

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
