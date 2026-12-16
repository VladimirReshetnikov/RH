import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorGeneral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrderMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Integral coordinates give an integral regular representation

Evaluate the coordinate vector on a single block. The evaluator and
the tensor injection are integral, and the regular matrix is normalized. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open RationalBlockRank (blockMetric_one)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra
open RationalResidualBlock (integer_of_matEq)
open RationalSplitColumn (inject evaluator_integer evaluator_vector)
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E h x : PTm n}

theorem integer_inject (m : PTm n) (ix : Γ ⊢[PRAAx] integerRect x h one) :
    Γ ⊢[PRAAx] integerRect (inject m h x) (m*h) m := by
  have t := integer_kron (integer_identity m) ix
  ipra_rw [Common.mul_one_right m] at t using [subst_integerRect]
  exact t

theorem integer_regular (basis : Γ ⊢[PRAAx] integerBasis E h)
    (ix : Γ ⊢[PRAAx] integerRect x h one) :
    Γ ⊢[PRAAx] integerMatrix (regRep E h x) h := by
  have eq := evaluator_vector (Γ := Γ) E one h x
  have int := integer_mul (evaluator_integer one basis) (integer_inject (one*h) ix)
  ipra_rw [one_mul h] at eq using [subst_matEq]
  ipra_rw [one_mul h] at int using [subst_integerRect]
  exact integer_of_matEq (wellFormedRect_regRep E h x)
    (matEq_symm (matEq_trans eq (blockMetric_one _ h))) int

#print axioms integer_regular

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
