import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalIntegerDeterminantSquare
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # Removing a trace determinant factor

A nonzero integral determinant has square at least one. Thus a product
identity gives an upper bound for the remaining determinant even when
the scale on the left vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs nonnegative_of_representation scalar_abs_represents)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open RationalAbsoluteProduct (abs_congr abs_mul le_abs)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalLE rationalLE_congr denominator_positive transitive eq_le)
open RationalArithmetic (multiply multiply_monotone)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one integer_square)
open RationalDivision (rationalEq_recode rationalEq_trans rationalEq_symm rationalEq_of_eq
  multiply_one_left multiply_one_right multiply_rationalEq_congr rationalEq_refl)
open RationalPrimeValuation (nonzero)
open RationalRepresentations (represents_self)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power power_succ power_zero)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D c d : PTm n}

theorem remove_factor (eq : Γ ⊢[PRAAx] rationalEq (multiply A B) C)
    (big : Γ ⊢[PRAAx] rationalLE (natCode one) (scalarAbs B))
    (value : Γ ⊢[PRAAx] rationalEq (multiply (natCode (pw d two)) (scalarAbs C)) (natCode (pw c two))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw d two)) (scalarAbs A)) (natCode (pw c two)) := by
  have pos := nonnegative_of_representation _ _ _ (denominator_positive (Γ := Γ) A)
    (scalar_abs_represents A _ _ (represents_self A))
  have unit := rationalEq_trans (rationalEq_of_eq (multiply_one_right (Γ := Γ) (scalarAbs A)))
    (rationalEq_recode _)
  have prod := rationalEq_trans (rationalEq_symm (abs_mul A B)) (abs_congr eq)
  have bound := transitive (eq_le (rationalEq_symm unit))
    (transitive (multiply_monotone _ _ _ pos big) (eq_le prod))
  exact transitive (multiply_monotone _ _ _ (natCode_nonnegative _) bound) (eq_le value)

theorem integer_power_big (den : Γ ⊢[PRAAx] denominatorOf D ≐ one)
    (nz : Γ ⊢[PRAAx] nonzero D) :
    Γ ⊢[PRAAx] rationalLE (natCode one) (scalarAbs (power D two)) := by
  have unit := rationalEq_trans (rationalEq_of_eq ((power_succ (Γ := Γ) D zero).eqTrans
    ((multiply_congr (power_zero D) (.eqRefl D)).eqTrans (multiply_one_left D)))) (rationalEq_recode D)
  have sq := (power_succ (Γ := Γ) D one).eqTrans (multiply_rationalEq_congr unit (rationalEq_refl D))
  exact transitive (rationalLE_congr (.eqRefl _) sq.eqSymm (integer_square D den nz)) (le_abs _)

theorem determinant_power_big {T m : PTm n} (int : Γ ⊢[PRAAx] integerMatrix T m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T m)) :
    Γ ⊢[PRAAx] rationalLE (natCode one) (scalarAbs (power (determinant T m) two)) :=
  integer_power_big (determinant_denominator_one T m int) nz

#print axioms remove_factor
#print axioms integer_power_big
#print axioms determinant_power_big

end LeanProofs.IPRA.Analysis.RationalSelectedTests
