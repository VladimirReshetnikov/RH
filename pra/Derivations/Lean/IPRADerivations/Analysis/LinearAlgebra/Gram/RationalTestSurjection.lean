import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestTransfer

/-! # A right inverse from the full test determinant

A positive cleared absolute determinant forces the Gram determinant
to be nonzero. Multiplying the tests by the inverse Gram matrix
then gives a section for the test forms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_mul)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (abs_natCode)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H E b e c d : PTm n}

theorem nonzero_of_scaled_abs {x : PTm n} (hc : Γ ⊢[PRAAx] le one c)
    (eq : Γ ⊢[PRAAx] rationalEq (multiply (natCode d) (scalarAbs x)) (natCode c)) :
    Γ ⊢[PRAAx] nonzero x := by
  have clear := rationalEq_trans (abs_mul (Γ := Γ) (natCode d) x)
    (rationalEq_trans (rationalEq_multiply_congr (abs_natCode d) (rationalEq_refl _)) eq)
  exact ((nonzero_multiply_iff _ _).iffMp (nonzero_of_abs hc clear)).andE₂

theorem right_inverse_of_nonzero
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H E b e) e)) :
    let T := matMul E (ratInv (metricGram H E b e) e) b e e
    Γ ⊢[PRAAx] matEq (matMul (forms H E b e) T e b e) (identityMat e) e e := by
  exact matEq_trans (matEq_symm (matMul_assoc (forms H E b e) E _ e b e e))
    (ratInv_mul_right (metricGram H E b e) e nz)

theorem right_inverse (hc : Γ ⊢[PRAAx] le one c)
    (eq : Γ ⊢[PRAAx] rationalEq
      (multiply (natCode (pw d two)) (scalarAbs (determinant (metricGram H E b e) e)))
      (natCode (pw c two))) :
    let T := matMul E (ratInv (metricGram H E b e) e) b e e
    Γ ⊢[PRAAx] matEq (matMul (forms H E b e) T e b e) (identityMat e) e e := by
  exact right_inverse_of_nonzero (nonzero_of_scaled_abs (pw_one_le hc two) eq)

#print axioms right_inverse

end LeanProofs.IPRA.Analysis.RationalSelectedTests
