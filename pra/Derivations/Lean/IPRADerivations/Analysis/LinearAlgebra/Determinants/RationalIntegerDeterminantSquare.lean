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

theorem integer_square (x : PTm n) (den : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (nz : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] rationalLE (natCode one) (multiply x x) := by
  let a := zabs (numeratorOf x)
  refine comparison_of_cleared _ _ one (a*a) one one (le_refl _) (le_refl _)
    (natCode_represents one) ?_ (mul_le_mul_right one (Common.one_le_mul a a nz nz))
  refine scalar_congr (.eqRefl _) ?_ ((congrMul den den).eqTrans (one_mul one)) (multiply_value x x)
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_ofNat, zabs_sq]

theorem integer_det_square (A m : PTm n) (int : Γ ⊢[PRAAx] integerMatrix A m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] rationalLE (natCode one) (multiply (determinant A m) (determinant A m)) :=
  integer_square _ (determinant_denominator_one A m int) nz

#print axioms integer_square
#print axioms integer_det_square

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral
