import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

/-! # Absolute determinant of a scaled inverse test block -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_mul abs_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBorderScale (border border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_refl rationalEq_multiply_congr rationalEq_symm rationalEq_trans)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {T U N h : PTm n}

theorem test_block_volume_of_product (int : Γ ⊢[PRAAx] integerMatrix T h)
    (prod : Γ ⊢[PRAAx] matEq (matMul T U h h h) (border N h) h h) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode (magnitude (determinant T h)))
      (scalarAbs (determinant U h))) (natCode (pw N h)) := by
  have size := abs_integer _ (determinant_denominator_one T h int)
  have det := rationalEq_trans (rationalEq_symm (determinant_matMul (Γ := Γ) T U h))
    (determinant_congr_matEq _ _ _ prod)
  have split := rationalEq_trans (rationalEq_symm (abs_mul _ _)) (abs_congr det)
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_symm size) (rationalEq_refl _))
    (rationalEq_trans split (border_abs N h))

theorem test_block_volume (int : Γ ⊢[PRAAx] integerMatrix T h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T h))
    (eq : Γ ⊢[PRAAx] matEq U (scaleMat (natCode N) (ratInv T h) h h) h h) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode (magnitude (determinant T h)))
      (scalarAbs (determinant U h))) (natCode (pw N h)) :=
  test_block_volume_of_product int (matEq_trans (matMul_congr_right T h h h eq)
    (matEq_trans (scaleMat_mul_left (natCode N) T (ratInv T h) h h h)
      (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_mul_right T h nz))))

#print axioms test_block_volume_of_product
#print axioms test_block_volume

end LeanProofs.IPRA.Analysis.RationalSelectedTests
