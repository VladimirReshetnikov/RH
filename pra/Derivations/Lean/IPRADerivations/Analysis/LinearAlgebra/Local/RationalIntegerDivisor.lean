import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

/-! # Bounding an integer determinant by a nonzero product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegerDivisor

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_mul abs_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_multiply_congr)
open RationalOrthogonalBasis (natCode_inj)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {T S b p x N : PTm n}

theorem magnitude_product
    (it : Γ ⊢[PRAAx] integerMatrix T b) (is' : Γ ⊢[PRAAx] integerMatrix S p)
    (prod : Γ ⊢[PRAAx] rationalEq (multiply (determinant T b) (determinant S p)) x)
    (absx : Γ ⊢[PRAAx] rationalEq (scalarAbs x) (natCode N)) :
    Γ ⊢[PRAAx] magnitude (determinant T b) * magnitude (determinant S p) ≐ N := by
  have t := abs_integer _ (determinant_denominator_one T b it)
  have s := abs_integer _ (determinant_denominator_one S p is')
  have scaled := rationalEq_trans (abs_mul _ _)
    (rationalEq_trans (rationalEq_multiply_congr t s) (rationalEq_of_eq (natCode_multiply _ _)))
  exact natCode_inj (rationalEq_trans (rationalEq_symm scaled) (rationalEq_trans (abs_congr prod) absx))

theorem right_factor {u v : PTm n} (hN : Γ ⊢[PRAAx] le one N)
    (eq : Γ ⊢[PRAAx] magnitude u * magnitude v ≐ N) :
    Γ ⊢[PRAAx] le (magnitude v) N ⋏ nonzero v := by
  have pos := le_congr (.eqRefl _) eq.eqSymm hN
  exact .andI (le_congr (one_mul _) eq (mul_le_mul_right _ (OrderTactics.one_le_of_mul_left pos)))
    (OrderTactics.one_le_of_mul_right pos)

theorem determinant_bound
    (it : Γ ⊢[PRAAx] integerMatrix T b) (is' : Γ ⊢[PRAAx] integerMatrix S p)
    (prod : Γ ⊢[PRAAx] rationalEq (multiply (determinant T b) (determinant S p)) x)
    (absx : Γ ⊢[PRAAx] rationalEq (scalarAbs x) (natCode N))
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (magnitude (determinant S p)) N ⋏ nonzero (determinant S p) :=
  right_factor hN (magnitude_product it is' prod absx)

#print axioms magnitude_product
#print axioms determinant_bound

end LeanProofs.IPRA.Analysis.RationalIntegerDivisor
