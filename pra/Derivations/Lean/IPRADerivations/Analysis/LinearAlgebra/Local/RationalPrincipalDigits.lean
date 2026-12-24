import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitInjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightBounds
import IPRADerivations.Foundations.IntegerRoot

/-! # Small integral columns for sampling the principal class

Using the radix one above the integer root of y gives at least y
distinct columns with height bounded by that root. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.IntegerRoot (root subst_root fits)
open RationalColumnHeight (height le_of_entries)
open RationalDigitColumns (column difference subst_difference difference_integer
  difference_bound translate_injective)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d y i j : PTm n}

def principalDigit (d y i : PTm n) := difference d (succ (root y d)) i zero

ipra_subst principalDigit [subst_difference,subst_root]

theorem principalDigit_integer (d y i : PTm n) :
    Γ ⊢[PRAAx] integerRect (principalDigit d y i) d one :=
  difference_integer d (succ (root y d)) i zero

theorem principalDigit_height (d y i : PTm n) :
    Γ ⊢[PRAAx] le (height (principalDigit d y i) d) (root y d) :=
  le_of_entries (principalDigit_integer d y i) (difference_bound d (root y d) i zero)

theorem principalDigit_injective (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i y) (hj : Γ ⊢[PRAAx] lt j y)
    (eq : Γ ⊢[PRAAx] matEq (principalDigit d y i) (principalDigit d y j) d one) :
    Γ ⊢[PRAAx] i ≐ j :=
  translate_injective (column d (succ (root y d)) zero) (Common.one_le_succ _)
    (fits hd (le_of_lt hi)) (fits hd (le_of_lt hj)) eq

#print axioms subst_principalDigit
#print axioms principalDigit_integer
#print axioms principalDigit_height
#print axioms principalDigit_injective

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
