import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerDivisor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugateAux

/-! # Absolute determinant identities for a scaled matrix equation

Taking determinants of L Y = u X gives a relation on the three
absolute determinants. The identity holds also for singular inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantTransfer

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq)
open RationalBorderScale (abs_natCode)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one power_natCode)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_multiply_congr)
open RationalIntegerDivisor (magnitude_product)
open RationalIntegralAdjugate (weight)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalMatrixAlgebra (matEq matMul determinant_matMul determinant_congr_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode natCode_multiply)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {L X Y m : PTm n}

theorem absolute_weight (ix : Γ ⊢[PRAAx] integerMatrix X m) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant X m)) (natCode (weight X m)) :=
  abs_integer _ (determinant_denominator_one X m ix)

theorem scaled_weight (u : PTm n) (ix : Γ ⊢[PRAAx] integerMatrix X m) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (scaleMat (natCode u) X m m) m))
      (natCode (pw u m * weight X m)) := by
  have scale := abs_congr (determinant_scaleMat (Γ := Γ) (natCode u) X m)
  have p := rationalEq_trans (abs_congr (rationalEq_of_eq (power_natCode (Γ := Γ) u m)))
    (abs_natCode _)
  exact rationalEq_trans scale (rationalEq_trans (abs_mul _ _)
    (rationalEq_trans (rationalEq_multiply_congr p (absolute_weight ix))
      (rationalEq_of_eq (natCode_multiply _ _))))

theorem weight_product {u : PTm n} (il : Γ ⊢[PRAAx] integerMatrix L m)
    (ix : Γ ⊢[PRAAx] integerMatrix X m) (iy : Γ ⊢[PRAAx] integerMatrix Y m)
    (eq : Γ ⊢[PRAAx] matEq (matMul L Y m m m) (scaleMat (natCode u) X m m) m m) :
    Γ ⊢[PRAAx] weight L m * weight Y m ≐ pw u m * weight X m :=
  magnitude_product il iy
    (rationalEq_trans (rationalEq_symm (determinant_matMul L Y m))
      (determinant_congr_matEq _ _ m eq)) (scaled_weight u ix)

#print axioms absolute_weight
#print axioms scaled_weight
#print axioms weight_product

end LeanProofs.IPRA.Analysis.RationalDeterminantTransfer
