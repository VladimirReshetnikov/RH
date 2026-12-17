import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

/-! Scaling a rational action changes its entry bound by the scalar
bound alone. For a nonzero scalar, the reciprocal rescales the
computed left inverse and preserves full column rank. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalActionScale

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal rationalEq_refl rationalEq_of_eq multiply_reciprocal_left)
open RationalEmbeddedLength (entries subst_entries entries_at column)
open RationalFullRankSolver (fullColumns leftInverse left_inverse full_of_left_inverse)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_multiply)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s A b k J H : PTm n}

theorem scale_product (s t A B b k r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat s A b k) (scaleMat t B k r) b k r)
      (scaleMat (multiply s t) (matMul A B b k r) b r) b r :=
  matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_left _ _ _ _ _ _))
      (scaleMat_scaleMat _ _ _ _ _))

theorem full_scale (hs : Γ ⊢[PRAAx] nonzero s) (hf : Γ ⊢[PRAAx] fullColumns A b k) :
    Γ ⊢[PRAAx] fullColumns (scaleMat s A b k) b k :=
  full_of_left_inverse (matEq_trans (scale_product (reciprocal s) s (leftInverse A b k) A k b k)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (multiply_reciprocal_left s hs))
      (left_inverse A b k hf)) (scaleMat_one _ _ _)))

theorem entries_scale (hs : Γ ⊢[PRAAx] bounded (embed s) J one)
    (hA : Γ ⊢[PRAAx] entries A b k H) :
    Γ ⊢[PRAAx] entries (scaleMat s A b k) b k (J * H) := by
  unfold entries column
  ipra_enter [hj,hi] with [hs,hA] using [subst_entries,subst_scaleMat,subst_cell,subst_embed,subst_bounded]
  exact bound_congr ((embed_congr (scaleMat_at _ _ _ _ _ _ hi hj)).eqTrans
    (embed_multiply _ _)).eqSymm (.eqRefl _) (.eqRefl _) (bounded_product_one hs (entries_at hA hi hj))

#print axioms scale_product
#print axioms full_scale
#print axioms entries_scale

end LeanProofs.IPRA.Analysis.RationalActionScale
