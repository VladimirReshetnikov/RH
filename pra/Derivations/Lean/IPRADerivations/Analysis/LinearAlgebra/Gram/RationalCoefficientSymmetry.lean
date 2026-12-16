import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoefficientProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTripleCoefficient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDifferentScalar

/-! # A coefficient of the product gives a multiplication pairing

Both the coefficient matrix and its product with any basis
operator are symmetric. This proves the adjoint identities
without computing the matrix of the inverse pairing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (subst_transpose)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)
open RationalSymmetricFactorization (symmetric symmetricRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a t h k : PTm n}

theorem coefficient_symmetric (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] symmetric (coefficientPair E t h) h := by
  unfold symmetric symmetricRow
  ipra_enter [hi,hj] with [alg,ht] using [subst_rationalEq,subst_cell,subst_coefficientPair,subst_isCommRatAlg]
  refine rationalEq_trans (rationalEq_of_eq (coefficientPair_at _ _ _ _ _ hi hj)) ?_
  exact rationalEq_trans (coefficient_swap alg ht hi hj)
    (rationalEq_of_eq (coefficientPair_at _ _ _ _ _ hj hi).eqSymm)

theorem product_symmetric (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (ht : Γ ⊢[PRAAx] lt t h)
    (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] symmetric (matMul (coefficientPair E t h) (entry E k) h h h) h := by
  unfold symmetric symmetricRow
  ipra_enter [hi,hj] with [alg,ht,hk] using [subst_rationalEq,subst_cell,subst_coefficientPair,
    subst_matMul,subst_entry,subst_isCommRatAlg]
  exact rationalEq_trans (coefficient_product _ ht hi hj)
    (rationalEq_trans (triple_swap alg ht hi hj hk) (rationalEq_symm (coefficient_product _ ht hj hi)))

theorem coefficient_pair (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] multiplicationPair E (coefficientPair E t h) h := by
  unfold multiplicationPair
  ipra_enter [hk] with [alg,ht] using [subst_matEq,subst_matMul,subst_transpose,subst_entry,
    subst_coefficientPair,subst_isCommRatAlg]
  have prod := symmetric_to_matEq_transpose (product_symmetric alg ht hk)
  have sym := symmetric_to_matEq_transpose (coefficient_symmetric alg ht)
  exact matEq_trans (matEq_symm prod) (matEq_trans (transpose_matMul _ _ _ _ _)
    (matMul_congr_right _ _ _ _ sym))

#print axioms coefficient_pair

end LeanProofs.IPRA.Analysis.RationalMetricGraph
