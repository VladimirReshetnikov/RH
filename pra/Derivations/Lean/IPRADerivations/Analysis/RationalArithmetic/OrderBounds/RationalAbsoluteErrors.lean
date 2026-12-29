import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteTriangle
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSubtractGap

/-! # Adding consecutive absolute error bounds for rational codes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbsoluteProduct

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE eq_le transitive)
open RationalArithmetic (add)
open RationalDivision (subtract)
open RationalOrderLaws (rationalLE_add_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x a b y e f g : PTm n}

theorem two_errors (h : Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract x a)) e)
    (k : Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract a y)) f) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract x y)) (add e f) :=
  transitive (abs_le_add_difference (subtract x y) (subtract x a))
    (rationalLE_add_nonneg h (transitive (eq_le abs_sub_cancel) k))

theorem three_errors (h : Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract x a)) e)
    (k : Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract a b)) f)
    (l : Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract b y)) g) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract x y)) (add (add e f) g) :=
  two_errors (two_errors h k) l

#print axioms two_errors
#print axioms three_errors

end LeanProofs.IPRA.Analysis.RationalAbsoluteProduct
