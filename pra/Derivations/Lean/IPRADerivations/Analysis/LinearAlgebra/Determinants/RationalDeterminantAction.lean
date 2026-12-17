import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantBound
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero

/-! # Three estimates for a rational determinant

Full rank gives a nonzero scalar. An entry bound controls its size.
At a prime the determinant factors can have denominators as long as
the product of the original matrices has integral entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianScalarDeterminant (determinant_bound)
open GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_rank)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral determinant_integral)
open RationalDivision (rationalEq_symm)
open RationalEmbeddedLength (entries subst_entries entries_at)
open RationalFullRankSolver (fullColumns)
open RationalGaussianEmbedding (embed)
open RationalMatrixAlgebra (matMul integralRect determinant_matMul integral_of_rationalEq
  integralMatrix_of_integralRect)
open RationalNonzero (nonzero_of_ne_zero)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup matrix_shape)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem RationalFillingAction.matrix_bounds {A m J : PTm n} (h : Γ ⊢[PRAAx] entries A m m J) :
    Γ ⊢[PRAAx] entryBounds (matrix A m m) m J := by
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [h] using [subst_entries,subst_bounded,subst_cell,subst_matrix]
  exact bound_congr (matrix_lookup _ _ _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) (entries_at h hi hj)

namespace RationalDeterminantAction

variable {A C m M J p : PTm n}

theorem det_nonzero (h : Γ ⊢[PRAAx] fullColumns A m m) :
    Γ ⊢[PRAAx] nonzero (determinant A m) := by
  have nz := scalar_det_nonzero_of_rank _ _ (matrix_shape A m m) h
  exact nonzero_of_ne_zero _ (.impI (nz.wk.impE ((determinant_embedding A m).wk.eqSymm.eqTrans Prf.hyp0)))

theorem det_bound (hm : Γ ⊢[PRAAx] le m M) (h : Γ ⊢[PRAAx] entries A m m J) :
    Γ ⊢[PRAAx] bounded (embed (determinant A m)) (pw (M * J) m) one :=
  bound_congr (determinant_embedding _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (determinant_bound _ _ _ _ hm (RationalFillingAction.matrix_bounds h))

theorem det_product_integral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralRect p (matMul C A m m m) m m) :
    Γ ⊢[PRAAx] integral p (multiply (determinant C m) (determinant A m)) :=
  integral_of_rationalEq hp (multiply_guard _ _) (rationalEq_symm (determinant_matMul C A m))
    (determinant_integral _ _ _ hp (integralMatrix_of_integralRect h))

#print axioms det_nonzero
#print axioms det_bound
#print axioms det_product_integral

end RationalDeterminantAction
end LeanProofs.IPRA.Analysis
