import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFormScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

/-! # Determinant of a change from a unimodular reference form -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_of_eq
  rationalEq_multiply_congr rationalEq_recode multiply_one_left)
open RationalMatrixAlgebra (determinant_congr_matEq determinant_matMul)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {R T h : PTm n}

theorem different_norm (nz : Γ ⊢[PRAAx] nonzero (determinant R h))
    (unit : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant R h)) (natCode one))
    (int : Γ ⊢[PRAAx] integerMatrix T h) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (formScalar R T h) h))
      (natCode (magnitude (determinant T h))) := by
  have factor := rationalEq_trans (determinant_congr_matEq _ _ _ (form_factor T nz))
    (determinant_matMul R (formScalar R T h) h)
  have prod := rationalEq_trans (abs_congr factor) (abs_mul _ _)
  refine rationalEq_trans (rationalEq_symm ?_) (abs_integer _ (determinant_denominator_one T h int))
  exact rationalEq_trans prod (rationalEq_trans (rationalEq_multiply_congr unit (rationalEq_refl _))
    (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)))

#print axioms different_norm

end LeanProofs.IPRA.Analysis.RationalMetricGraph
