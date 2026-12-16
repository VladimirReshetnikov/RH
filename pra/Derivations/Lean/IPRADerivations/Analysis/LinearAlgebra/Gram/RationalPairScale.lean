import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar

/-! # Normalizing a two-block norm identity

If the term c vanishes, the positive divisor k used to normalize
the minor need not equal the scale r of the two blocks. The single
compatibility equation kc = rc suffices in either case. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalAlgebra (multiply_associative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (abs_natCode)
open RationalDivision (rationalEq_trans rationalEq_refl rationalEq_symm rationalEq_of_eq
  rationalEq_multiply_congr)
open RationalJacobiScalar (cancel_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {k d r c x y z : PTm n}

private theorem pair_scale (h : Γ ⊢[PRAAx] k*c ≐ r*c) :
    Γ ⊢[PRAAx] pw r two*pw c two ≐ pw k two*pw c two := by
  ipra_rw [Common.pw_two r,Common.pw_two c,Common.pw_two k]
  have swap (a : PTm n) : Γ ⊢[PRAAx] a*a*(c*c) ≐ a*c*(a*c) := by ipra_ring
  exact (swap r).eqTrans ((congrMul h.eqSymm h.eqSymm).eqTrans (swap k).eqSymm)

private theorem shift_scale {u v w t : PTm n}
    (h : Γ ⊢[PRAAx] u*v ≐ w*t) (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode u) (multiply (natCode v) x))
      (multiply (natCode w) (multiply (natCode t) x)) := by
  have a := (natCode_multiply (Γ := Γ) u v).eqTrans
    ((natCode_congr h).eqTrans (natCode_multiply w t).eqSymm)
  exact rationalEq_trans (rationalEq_of_eq (multiply_associative _ _ _).eqSymm)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq a) (rationalEq_refl x))
      (rationalEq_of_eq (multiply_associative _ _ _)))

theorem normalize_pair (hk : Γ ⊢[PRAAx] le one k) (h : Γ ⊢[PRAAx] k*c ≐ r*c)
    (minor : Γ ⊢[PRAAx] rationalEq x (natCode (k*d)))
    (val : Γ ⊢[PRAAx] rationalEq (multiply (multiply x x) (scalarAbs y)) (natCode (pw c two)))
    (gram : Γ ⊢[PRAAx] rationalEq z (multiply (natCode (pw r two)) y)) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode (pw d two)) (scalarAbs z)) (natCode (pw c two)) := by
  have sq := rationalEq_trans (rationalEq_multiply_congr minor minor)
    (rationalEq_of_eq ((natCode_multiply _ _).eqTrans (natCode_congr (Common.pw_two _).eqSymm)))
  have val' := rationalEq_trans
    (rationalEq_multiply_congr (rationalEq_symm sq) (rationalEq_refl _)) val
  have scale := rationalEq_trans (abs_congr gram) (rationalEq_trans (abs_mul _ _)
    (rationalEq_multiply_congr (abs_natCode _) (rationalEq_refl _)))
  apply cancel_left (nonzero_of_abs (pw_one_le hk two) (abs_natCode _))
  have move : Γ ⊢[PRAAx] pw k two * pw d two ≐ pw (k*d) two := by
    ipra_rw [Common.pw_two k,Common.pw_two d,Common.pw_two (k*d)]
    ipra_ring
  have swap := shift_scale (Γ := Γ) (mul_comm (pw d two) (pw r two)) (scalarAbs y)
  refine rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) scale) swap)) ?_
  refine rationalEq_trans (shift_scale (mul_comm _ _) _) ?_
  have join := (natCode_multiply (Γ := Γ) (pw k two) (pw d two)).eqTrans
    (natCode_congr move)
  have inner := rationalEq_trans (rationalEq_of_eq (multiply_associative _ _ _).eqSymm)
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq join) (rationalEq_refl _)) val')
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) inner)
    (rationalEq_of_eq ((natCode_multiply _ _).eqTrans
      ((natCode_congr (pair_scale h)).eqTrans (natCode_multiply _ _).eqSymm)))

#print axioms normalize_pair

end LeanProofs.IPRA.Analysis.RationalSelectedTests
