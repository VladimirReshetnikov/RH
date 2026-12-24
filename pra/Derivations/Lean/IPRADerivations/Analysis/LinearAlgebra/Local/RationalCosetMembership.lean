import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetEquivalence

/-! # The block of the zero column detects lattice membership

Given any integral preimage, the column has the zero column's label.
Conversely a successful test gives an explicit integral preimage.
The label of zero need not be the number zero. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

open RationalIntegralBlocks (integer_zero)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d X T : PTm n}

theorem code_zero_of_product (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (it : Γ ⊢[PRAAx] integerRect T d one)
    (e : Γ ⊢[PRAAx] matEq X (matMul A T d d one) d one) :
    Γ ⊢[PRAAx] code A d X ≐ code A d (zeroMat d one) :=
  code_eq_of_difference ia nz hd ix (integer_zero d one) it
    (matEq_trans (matSub_zero_right X d one) e)

theorem product_of_code_zero (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (e : Γ ⊢[PRAAx] code A d X ≐ code A d (zeroMat d one)) :
    Γ ⊢[PRAAx] integerRect (witness A d X (zeroMat d one)) d one ⋏
      matEq X (matMul A (witness A d X (zeroMat d one)) d d one) d one := by
  have h := collision ia nz ix (integer_zero d one) e
  exact .andI h.andE₁ (matEq_trans (matEq_symm (matSub_zero_right X d one)) h.andE₂)

#print axioms code_zero_of_product
#print axioms product_of_code_zero

end LeanProofs.IPRA.Analysis.RationalCosetCode
