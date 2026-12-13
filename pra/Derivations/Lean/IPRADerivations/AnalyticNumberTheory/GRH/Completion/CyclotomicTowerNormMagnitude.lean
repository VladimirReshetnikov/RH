import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerNormColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsIntegerCompanion
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelDifferentNorm

/-! The exact integer norm and discriminant factors contributed by a common divisor of all coefficients in a monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerNormMagnitude

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open CyclotomicRowsIntegerCompanion (integerRows multiplication_matrix_integer)
open CyclotomicRowsIntegerScalars (integer_natCode)
open CyclotomicTowerNormColumns (multiple scalar_norm)
open FinalLevelDifferentNorm (normMagnitude discriminant)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalMonicScalarNorm (norm)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalDeterminantPrimeIntegral (determinant_denominator_one)
open private magnitude magnitude_represents magnitude_product positive_left_factor from IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelDifferentNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem magnitude_nat (q : PTm n) :
    Γ ⊢[PRAAx] magnitude (natCode q) ≐ q :=
  (magnitude_represents _ _ (natCode_represents q)).eqTrans
    ((congrMul (zabs_ofNat q) (integer_natCode q)).eqTrans (Common.mul_one_right q))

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
  have value : Γ ⊢[PRAAx] RationalArithmetic.represents (norm F G f) (numeratorOf (norm F G f)) one :=
    scalar_congr (.eqRefl _) (ZT.derive rfl) dg (RationalRepresentations.represents_self (norm F G f))
  have eq := scalar_norm F G A f R hf hF hG hA h
  exact (magnitude_product _ _ _ _ (integer_natCode _) da eq value).eqSymm.eqTrans
    (congrMul (magnitude_nat _) (.eqRefl _))

theorem lower (F G A f R : PTm n)
    (nonzero : Γ ⊢[PRAAx] le one (normMagnitude F G f))
    (eq : Γ ⊢[PRAAx] normMagnitude F G f ≐ pw R f*normMagnitude F A f) :
    Γ ⊢[PRAAx] le (pw R f) (normMagnitude F G f) := by
  have pos := positive_left_factor (normMagnitude F A f) (pw R f)
    (le_congr (.eqRefl _) (eq.eqTrans (mul_comm _ _)) nonzero)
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
