import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.DiophantineNumberTheory.IrrationalSqrt

/-! # Integer roots of integral rational squares

Clearing the denominator of the root gives a natural square equation.
The coprime quotient argument recovers its canonical integer root. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.IrrationalSqrt (square_of_rational_root)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq denominator_positive)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_refl rationalEq_symm
  rationalEq_recode multiply_one_right)
open RationalSplitFractions (split_eq)
open RationalSupMetric (denominatorOf)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y : PTm n}

theorem square_magnitude (den : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (sq : Γ ⊢[PRAAx] rationalEq x (multiply y y)) :
    Γ ⊢[PRAAx] magnitude x ≐ pw (isqrt (magnitude x)) two := by
  let z := multiply (scalarAbs y) (scalarAbs y)
  have unit := rationalEq_trans (rationalEq_of_eq (multiply_one_right (Γ := Γ) z)) (rationalEq_recode z)
  have prod := rationalEq_trans (abs_congr sq) (rationalEq_trans (abs_mul y y) (rationalEq_symm unit))
  have pos := denominator_positive (Γ := Γ) y
  have clear := split_eq (A := magnitude y) (C := magnitude y) pos pos (le_refl one) (le_refl one) prod
    (rationalEq_refl (scalarAbs y)) (rationalEq_refl (scalarAbs y)) (rationalEq_refl (natCode one))
    (abs_integer x den)
  refine Prf.eqTrans (square_of_rational_root (p := magnitude y) (Common.pos_of_one_le pos) ?_)
    (Common.pw_two _).eqSymm
  exact Prf.eqTrans (by ipra_ring) (clear.eqSymm.eqTrans (by ipra_ring))

theorem integer_root (den : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (sq : Γ ⊢[PRAAx] rationalEq x (multiply y y)) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs x) (natCode (pw (isqrt (magnitude x)) two)) :=
  rationalEq_trans (abs_integer x den) (rationalEq_of_eq (natCode_congr (square_magnitude den sq)))

#print axioms integer_root

end LeanProofs.IPRA.Analysis.RationalCoupled
