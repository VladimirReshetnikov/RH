import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # The norm of a scaled difference in a rational star algebra

Passing (1 − u* u) δ δ* = D through the regular representation
gives a determinant formula with two equal norm factors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_split)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_of_eq
  rationalEq_multiply_congr)
open RationalMatrixAlgebra (matEq matMul identityMat matEq_trans determinant_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isStarAlg isRatAlg_leftUnit algNorm algMul algStar
  regRep regRep_congr_matEq regRep_sub regRep_algMul algNorm_mul algNorm_star)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h u δ D : PTm n}

theorem star_norm_product (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (eq : Γ ⊢[PRAAx] matEq (algMul E h (matSub a (algMul E h (algStar C h u) u) h one)
      (algMul E h δ (algStar C h δ))) D h one) :
    Γ ⊢[PRAAx] rationalEq (multiply (multiply (algNorm E h δ) (algNorm E h δ))
      (determinant (matSub (identityMat h)
        (matMul (regRep E h (algStar C h u)) (regRep E h u) h h h) h h) h)) (algNorm E h D) := by
  have alg := star.andE₁.andE₁
  have sub := matEq_trans (regRep_sub E h a _)
    (matSub_congr_matEq (isRatAlg_leftUnit alg) (regRep_algMul E a h (algStar C h u) u alg))
  have sq := rationalEq_trans (algNorm_mul E a h δ (algStar C h δ) alg)
    (rationalEq_multiply_congr (rationalEq_refl _) (algNorm_star E a C h δ star))
  refine rationalEq_trans (rationalEq_of_eq (multiply_commutative _ _)) ?_
  refine rationalEq_trans (rationalEq_symm
    (rationalEq_multiply_congr (determinant_congr_matEq _ _ h sub) sq)) ?_
  exact rationalEq_trans (rationalEq_symm (algNorm_mul E a h _ _ alg))
    (determinant_congr_matEq _ _ h (regRep_congr_matEq eq))

theorem star_norm_product_abs (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (eq : Γ ⊢[PRAAx] matEq (algMul E h (matSub a (algMul E h (algStar C h u) u) h one)
      (algMul E h δ (algStar C h δ))) D h one) :
    Γ ⊢[PRAAx] rationalEq (multiply (multiply (scalarAbs (algNorm E h δ)) (scalarAbs (algNorm E h δ)))
      (scalarAbs (determinant (matSub (identityMat h)
        (matMul (regRep E h (algStar C h u)) (regRep E h u) h h h) h h) h))) (scalarAbs (algNorm E h D)) :=
  rationalEq_symm (abs_split (rationalEq_symm (star_norm_product star eq)))

#print axioms star_norm_product
#print axioms star_norm_product_abs

end LeanProofs.IPRA.Analysis.RationalSelectedTests
