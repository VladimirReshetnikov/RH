import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # A lower bound for the square of a nonzero integer determinant -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalAbsoluteProduct (integer_square integer_square_at)

theorem integer_det_square_at (A m : PTm n) {z : PTm n} (int : Γ ⊢[PRAAx] integerMatrix A m)
    (low : Γ ⊢[PRAAx] le z (zabs (numeratorOf (determinant A m)))) :
    Γ ⊢[PRAAx] rationalLE (natCode (pw z two)) (multiply (determinant A m) (determinant A m)) :=
  integer_square_at _ (determinant_denominator_one A m int)
    (le_congr (Common.pw_two z).eqSymm (.eqRefl _) (Common.mul_le_mul low low))

theorem integer_det_square (A m : PTm n) (int : Γ ⊢[PRAAx] integerMatrix A m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] rationalLE (natCode one) (multiply (determinant A m) (determinant A m)) :=
  integer_square _ (determinant_denominator_one A m int) nz

#print axioms integer_det_square_at
#print axioms integer_square
#print axioms integer_det_square

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral
