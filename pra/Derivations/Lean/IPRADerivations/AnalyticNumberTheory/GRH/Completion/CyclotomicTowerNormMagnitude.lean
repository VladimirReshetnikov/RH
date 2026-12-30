import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerNormColumns
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsIntegerCompanion
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCofactorNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelTargetPower

/-! The exact integer norm and discriminant factors contributed by a common divisor of all coefficients in a monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormMagnitude

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open CyclotomicRowsIntegerCompanion (integerRows multiplication_matrix_integer)
open CyclotomicTowerNormColumns (multiple scalar_norm)
open FinalLevelDifferentNorm (normMagnitude discriminant)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalSyntheticBounds (natCode_represents)
open RationalRepresentationOrder (represents_numerator_of_denominator_one zabs_mul_of_rationalEq)
open RationalDeterminantPrimeIntegral (determinant_denominator_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor (F G A f R : PTm n)
    (hf : Γ ⊢[PRAAx] le one f)
    (hF : Γ ⊢[PRAAx] rowShape F f zero) (hG : Γ ⊢[PRAAx] rowShape G f zero)
    (hA : Γ ⊢[PRAAx] rowShape A f zero)
    (iF : Γ ⊢[PRAAx] integerRows F f zero) (iG : Γ ⊢[PRAAx] integerRows G f zero)
    (iA : Γ ⊢[PRAAx] integerRows A f zero)
    (h : Γ ⊢[PRAAx] multiple G A f R) :
    Γ ⊢[PRAAx] normMagnitude F G f ≐ pw R f*normMagnitude F A f := by
  have dg := determinant_denominator_one _ _ (multiplication_matrix_integer F G f hf hF hG iF iG)
  have da := determinant_denominator_one _ _ (multiplication_matrix_integer F A f hf hF hA iF iA)
  have eq := scalar_norm F G A f R hf hF hG hA h
  exact (zabs_mul_of_rationalEq (natCode_represents _) (represents_numerator_of_denominator_one da)
    eq (represents_numerator_of_denominator_one dg)).eqSymm.eqTrans
      (congrMul (zabs_ofNat _) (.eqRefl _))

theorem lower (F G A f R : PTm n)
    (nonzero : Γ ⊢[PRAAx] le one (normMagnitude F G f))
    (eq : Γ ⊢[PRAAx] normMagnitude F G f ≐ pw R f*normMagnitude F A f) :
    Γ ⊢[PRAAx] le (pw R f) (normMagnitude F G f) := by
  have pos := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) eq nonzero)
  exact le_congr (Common.mul_one_right _) eq.eqSymm (mul_le_mul_left _ pos)

theorem discriminant_lower (F G d f R : PTm n)
    (bound : Γ ⊢[PRAAx] le (pw R f) (normMagnitude F G f)) :
    Γ ⊢[PRAAx] le (pw d f*pw R (two*f)) (discriminant F G d f) := by
  have exponent : Γ ⊢[PRAAx] pw (pw R f) two ≐ pw R (two*f) :=
    (pw_pow R f two).eqTrans (congrAp2 powF (mul_comm f two) (.eqRefl _))
  exact mul_le_mul_left _ (le_congr exponent (.eqRefl _) (pw_le_pw two bound))

#print axioms factor
#print axioms lower
#print axioms discriminant_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormMagnitude
