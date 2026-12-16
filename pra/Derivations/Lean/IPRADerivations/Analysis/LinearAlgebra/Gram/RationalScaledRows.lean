import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Divisibility from scaling the last h rows of an integral matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open GaussianRationalSyntheticBounds (natCode_multiply)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalBlockMatrices (blockDiagMat determinant_blockDiag_id_left)
open RationalBorderScale (border border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_of_eq rationalEq_multiply_congr rationalEq_symm rationalEq_trans)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {M B N b p h : PTm n}

theorem scaled_magnitude (dim : Γ ⊢[PRAAx] b ≐ p+h)
    (im : Γ ⊢[PRAAx] integerMatrix M b) (ib : Γ ⊢[PRAAx] integerMatrix B b)
    (eq : Γ ⊢[PRAAx] matEq M (matMul (blockDiagMat (identityMat p) (border N h) p h) B b b b) b b) :
    Γ ⊢[PRAAx] magnitude (determinant M b) ≐ pw N h * magnitude (determinant B b) := by
  let S := blockDiagMat (identityMat p) (border N h) p h
  have split := rationalEq_trans (determinant_congr_matEq _ _ _ eq) (determinant_matMul S B b)
  have block := rationalEq_trans (rationalEq_of_eq (determinant_congr (.eqRefl S) dim))
    (determinant_blockDiag_id_left (border N h) p h)
  have scale := rationalEq_trans (abs_congr block) (border_abs N h)
  have m := abs_integer _ (determinant_denominator_one M b im)
  have base := abs_integer _ (determinant_denominator_one B b ib)
  refine natCode_inj (rationalEq_trans (rationalEq_symm m) (rationalEq_trans (abs_congr split) ?_))
  exact rationalEq_trans (abs_mul _ _) (rationalEq_trans (rationalEq_multiply_congr scale base)
    (rationalEq_of_eq (natCode_multiply _ _)))

theorem scaled_rows (dim : Γ ⊢[PRAAx] b ≐ p+h) (nz : Γ ⊢[PRAAx] nonzero (determinant M b))
    (im : Γ ⊢[PRAAx] integerMatrix M b) (ib : Γ ⊢[PRAAx] integerMatrix B b)
    (eq : Γ ⊢[PRAAx] matEq M (matMul (blockDiagMat (identityMat p) (border N h) p h) B b b b) b b) :
    Γ ⊢[PRAAx] dvd (pw N h) (magnitude (determinant M b)) := by
  have factor := scaled_magnitude dim im ib eq
  have pos := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl one) factor nz)
  exact dvd_of_eq' (Common.pos_of_one_le pos) factor

#print axioms scaled_rows

end LeanProofs.IPRA.Analysis.RationalCoupled
