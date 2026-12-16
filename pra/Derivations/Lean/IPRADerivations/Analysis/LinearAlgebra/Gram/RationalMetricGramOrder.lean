import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDeterminantOrder

/-! # Determinant comparison after adding a Gram matrix

The diagonal entries of a Gram matrix stay nonnegative under every
change of basis. In the basis diagonalizing the sum this gives exactly
the diagonal comparison needed for Hadamard's inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open RationalArgmin (rationalLE subst_rationalLE reflexive)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_right_factor)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_at matAdd_congr_matEq)
open RationalOrthogonalBasis (metricGram_diag_eq_quadForm)
open RationalPositiveDefiniteInverse (quadForm_nonneg rationalLE_of_rationalEq
  rationalLE_of_rationalEq_right rationalLE_add_nonneg)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalLocalExceptional (matMul_add_right matMul_add_left)
open RationalDivision (add_zero_right rationalEq_of_eq rationalEq_recode rationalEq_symm
  rationalEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem metricGram_add_metric (D E B m k : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (matAdd D E m m) B m k)
      (matAdd (metricGram D B m k) (metricGram E B m k) k k) k k :=
  matEq_trans (matMul_congr_left B k m k (matMul_add_right _ D E k m m))
    (matMul_add_left _ _ B k m k)

theorem diagLe_of_gram_add (G C b D S m : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (eq : Γ ⊢[PRAAx] matEq (matAdd D (metricGram G C b m) m m) S m m) :
    Γ ⊢[PRAAx] diagLe D S m := by
  unfold diagLe
  ipra_enter [hi] with [sg,pg,eq] using [subst_symmetric,subst_positivePivots,
    subst_matEq,subst_matAdd,subst_metricGram,subst_cell,subst_rationalLE]
  have pos := rationalLE_of_rationalEq_right
    (rationalEq_symm (metricGram_diag_eq_quadForm _ (Syn.shift C) _ _ _ hi)) (quadForm_nonneg _ _ _ sg pg)
  have right := rationalEq_trans (rationalEq_of_eq (matAdd_at _ _ _ _ _ _ hi hi).eqSymm)
    (matEq_at eq hi hi)
  exact rationalLE_of_rationalEq
    (rationalEq_trans (rationalEq_of_eq (add_zero_right _)) (rationalEq_recode _)) right
    (rationalLE_add_nonneg (reflexive _) pos)

theorem determinant_le_of_gram_add (G C b D S m : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (sd : Γ ⊢[PRAAx] symmetric D m) (pd : Γ ⊢[PRAAx] positivePivots D m)
    (ss : Γ ⊢[PRAAx] symmetric S m) (ps : Γ ⊢[PRAAx] positivePivots S m)
    (eq : Γ ⊢[PRAAx] matEq (matAdd D (metricGram G C b m) m m) S m m) :
    Γ ⊢[PRAAx] rationalLE (determinant D m) (determinant S m) := by
  let B := basis S m
  refine determinant_le sd pd ss ps (diagLe_of_gram_add G (matMul C B b m m) b _ _ m sg pg ?_)
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ m m) (metricGram_right_factor G C B b m m))
    (matEq_trans (matEq_symm (metricGram_add_metric _ _ B m m))
      (metricGram_congr_matEq eq (matEq_refl B m m)))

#print axioms diagLe_of_gram_add
#print axioms determinant_le_of_gram_add

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
