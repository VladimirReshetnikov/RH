import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! # A lower bound for the square of a nonzero integer determinant -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalMetric (comparison_of_cleared)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply multiply_value)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_square_at (x : PTm n) {z : PTm n} (den : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (low : Γ ⊢[PRAAx] le z (zabs (numeratorOf x)*zabs (numeratorOf x))) :
    Γ ⊢[PRAAx] rationalLE (natCode z) (multiply x x) := by
  let a := zabs (numeratorOf x)
  refine comparison_of_cleared _ _ z (a*a) one one (le_refl _) (le_refl _)
    (natCode_represents z) ?_ (le_congr (mul_comm z one) (.eqRefl _) (mul_le_mul_right one low))
  refine scalar_congr (.eqRefl _) ?_ ((congrMul den den).eqTrans (one_mul one)) (multiply_value x x)
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_ofNat, zabs_sq]

theorem integer_det_square_at (A m : PTm n) {z : PTm n} (int : Γ ⊢[PRAAx] integerMatrix A m)
    (low : Γ ⊢[PRAAx] le z (zabs (numeratorOf (determinant A m)))) :
    Γ ⊢[PRAAx] rationalLE (natCode (pw z two)) (multiply (determinant A m) (determinant A m)) :=
  integer_square_at _ (determinant_denominator_one A m int)
    (le_congr (Common.pw_two z).eqSymm (.eqRefl _) (Common.mul_le_mul low low))

theorem integer_square (x : PTm n) (den : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (nz : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] rationalLE (natCode one) (multiply x x) :=
  integer_square_at x den (Common.one_le_mul _ _ nz nz)

theorem integer_det_square (A m : PTm n) (int : Γ ⊢[PRAAx] integerMatrix A m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] rationalLE (natCode one) (multiply (determinant A m) (determinant A m)) :=
  integer_square _ (determinant_denominator_one A m int) nz

#print axioms integer_det_square_at
#print axioms integer_square
#print axioms integer_det_square

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral
