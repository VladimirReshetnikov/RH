import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowSliceBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # Applying the pairing by multiplication in the algebra -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalRowEvaluation (slice_dot)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg regRep subst_regRep
  matMul_stdCol stdCol colOfMat_at)
open RationalSymmetricProduct (regular_col)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d e i : PTm n}

/-- Associativity and commutativity identify the two ways to apply
the functional to a product of a standard column and X. -/
theorem apply_cell (τ X : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (form E d τ) X d d one) i zero)
      (cell (matMul τ (regRep E d X) one d d) zero i) := by
  let R := regRep E d X
  have sym := RationalCommutingBasis.symmetric alg.andE₁.andE₁ alg.andE₂ hi
  have col := matEq_trans (matMul_stdCol R d d i hi) (regular_col X sym hi)
  have left := matEq_trans (matMul_assoc τ (entry E i) X one d d one)
    (matMul_congr_right τ one d one (matEq_symm col))
  have right := matEq_trans (matEq_symm (matMul_assoc τ R (stdCol d i) one d d one))
    (matMul_stdCol (matMul τ R one d d) one d i hi)
  refine rationalEq_trans (rationalEq_of_eq (slice_dot X hi (form_row E τ hi))) ?_
  exact rationalEq_trans (matEq_at (matEq_trans left right) (le_refl one) (le_refl one))
    (rationalEq_of_eq (colOfMat_at _ _ _ _ (le_refl one)))

theorem apply_form (τ X : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E e d) :
    Γ ⊢[PRAAx] matEq (matMul (form E d τ) X d d one)
      (transpose (matMul τ (regRep E d X) one d d) one d) d one := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [alg] using [subst_isCommRatAlg,subst_rationalEq,subst_cell,
    subst_matMul,subst_form,subst_transpose,subst_regRep]
  refine rationalEq_trans ?_ (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hi hj).eqSymm)
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_rationalEq,subst_cell]
  exact apply_cell _ _ alg hi

#print axioms apply_cell
#print axioms apply_form

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
