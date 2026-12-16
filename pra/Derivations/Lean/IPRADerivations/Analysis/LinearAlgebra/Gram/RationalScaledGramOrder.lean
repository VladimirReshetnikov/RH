import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricGramOrder

/-! # Determinant comparison with a scaled upper form

The basis diagonalizing S also diagonalizes s S. The lower form
and the Gram summand give the diagonal comparison directly. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalLE subst_rationalEq)
open RationalDivision (rationalEq_refl rationalEq_of_eq multiply_rationalEq_congr multiply_zero_right)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots positive_pivots_factor_nonzero)
open RationalPositiveDefiniteInverse (ratInv_nonzero_det pd_metric_isDiag)
open RationalLiftChainExchange (metricGram_scale_metric metricGram_right_factor metricGram_congr_matEq)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq)
open RationalLocalSmith (isDiagMat isDiagMat_at subst_isDiagMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_diagonal (s : PTm n) {Z m : PTm n} (h : Γ ⊢[PRAAx] isDiagMat Z m) :
    Γ ⊢[PRAAx] isDiagMat (scaleMat s Z m m) m := by
  unfold isDiagMat
  ipra_enter [hi,hj,ne] with [h] using [subst_isDiagMat,subst_scaleMat,subst_cell,
    subst_rationalEq,subst_scalarZero]
  apply rationalEq_of_eq
  exact (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) (isDiagMat_at h hi hj ne)).eqTrans
      (multiply_zero_right _))

theorem determinant_le_of_scaled_add (G C b D S m s : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (sd : Γ ⊢[PRAAx] symmetric D m) (pd : Γ ⊢[PRAAx] positivePivots D m)
    (ss : Γ ⊢[PRAAx] symmetric S m) (ps : Γ ⊢[PRAAx] positivePivots S m)
    (eq : Γ ⊢[PRAAx] matEq (matAdd D (metricGram G C b m) m m) (scaleMat s S m m) m m) :
    Γ ⊢[PRAAx] rationalLE (determinant D m) (determinant (scaleMat s S m m) m) := by
  let B := basis S m
  have nz := ratInv_nonzero_det _ _ (positive_pivots_factor_nonzero S m ss ps)
  have diag := matEq_trans (metricGram_scale_metric s S B m m)
    (scaleMat_congr_matEq (rationalEq_refl s) (diagonalize ss ps))
  refine determinant_le_of_diagonal_basis sd pd nz diag (scale_diagonal s (pd_metric_isDiag _ _))
    (diagLe_of_gram_add G (matMul C B b m m) b _ _ m sg pg ?_)
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ m m) (metricGram_right_factor G C B b m m))
    (matEq_trans (matEq_symm (metricGram_add_metric _ _ B m m))
      (metricGram_congr_matEq eq (matEq_refl B m m)))

#print axioms scale_diagonal
#print axioms determinant_le_of_scaled_add

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
