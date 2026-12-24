import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedPair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Vanishing and positivity of the absolute norm

In positive dimension a zero column agrees with its dilation by zero.
For a nonzero balanced column the height bound forces a positive norm. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height_pos)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq_symm matEq_trans)
open RationalNaturalScaling (scale_zero)
open RationalOrthogonalBasis (vecZero vecZero_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d C X : PTm n}

theorem norm_of_zero (base : Γ ⊢[PRAAx] integerBasis E d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hd : Γ ⊢[PRAAx] le one d)
    (hz : Γ ⊢[PRAAx] vecZero X d) :
    Γ ⊢[PRAAx] norm E d X ≐ zero := by
  have eq := matEq_trans (vecZero_matEq hz) (matEq_symm (scale_zero X d one))
  exact (norm_scale (c := zero) base ix eq).eqTrans
    (mul_eq_zero_of_left (Common.pw_zero_base (Common.pos_of_one_le hd)))

theorem balanced_norm_pos (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (h : Γ ⊢[PRAAx] balanced E d C X) :
    Γ ⊢[PRAAx] le one (norm E d X) :=
  OrderTactics.one_le_of_mul_right (a := pw C d) (le_trans (pw_one_le (height_pos live) d) h)

#print axioms norm_of_zero
#print axioms balanced_norm_pos

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
