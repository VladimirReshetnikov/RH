import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalLattice

/-! # Reading a matrix product through an equal row -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArithmetic (subst_multiply)
open RationalBlockMatrices (subMat subMat_at subst_subMat)
open RationalColumnBudget (scalar subst_scalar)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_trans multiply_rationalEq_congr)
open RationalMatrixAlgebra (matEq matEq_at subst_matEq matMul matMul_cell_ext cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A r m d U : PTm n}

/-- Rational equality of one row gives literal equality of the product
entries, since multiplication normalizes its output. -/
theorem slice_dot (X : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (slice : Γ ⊢[PRAAx] matEq (subMat A r zero one d) U one d) :
    Γ ⊢[PRAAx] cell (matMul A X m d one) r zero ≐ dot U d X := by
  refine matMul_cell_ext hr (le_refl one) (le_refl one) (le_refl one) ?_
  ipra_enter [hk] with [slice] using [subst_matEq,subst_subMat,subst_cell,subst_multiply]
  refine multiply_rationalEq_congr ?_ (rationalEq_refl _)
  refine rationalEq_trans (rationalEq_of_eq (Prf.eqSymm ?_)) (matEq_at slice (le_refl one) hk)
  exact (subMat_at _ _ _ _ _ _ _ (le_refl one) hk).eqTrans
    (cell_congr (.eqRefl _) (add_zero _) (zero_add _))

theorem slice_value (X : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (slice : Γ ⊢[PRAAx] matEq (subMat A r zero one d) U one d) :
    Γ ⊢[PRAAx] scalar (cell (matMul A X m d one) r zero) ≐ zabs (value U d X) := by
  change Γ ⊢[PRAAx] _ ≐ scalar (dot U d X)
  ipra_rw [slice_dot X hr slice] using [subst_scalar]

#print axioms slice_dot
#print axioms slice_value

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
