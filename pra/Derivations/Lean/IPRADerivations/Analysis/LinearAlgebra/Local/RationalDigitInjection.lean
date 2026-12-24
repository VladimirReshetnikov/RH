import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitBox

/-! # A translated digit column determines the original word

Subtracting the same center preserves injectivity on words below
the radix power. The center can be any rational column. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalDigitColumns

open_ipra
open RationalMatrixAlgebra (matEq matEq_refl matEq_symm matEq_trans)
open RationalMatrixTraceAndProjectors (matSub matSub_self matSub_congr_matEq matAdd_cancel_right)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq vecZero_zeroMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b d v w : PTm n}

theorem column_injective (hb : Γ ⊢[PRAAx] le one b)
    (hv : Γ ⊢[PRAAx] lt v (pw b d)) (hw : Γ ⊢[PRAAx] lt w (pw b d))
    (eq : Γ ⊢[PRAAx] matEq (column d b v) (column d b w) d one) :
    Γ ⊢[PRAAx] v ≐ w := by
  have h := matEq_trans (matSub_congr_matEq eq (matEq_refl (column d b w) d one))
    (matSub_self _ _ _)
  exact eq_of_difference_zero hb hv hw (vecZero_congr_matEq (matEq_symm h) (vecZero_zeroMat d))

theorem translate_injective (Z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hv : Γ ⊢[PRAAx] lt v (pw b d)) (hw : Γ ⊢[PRAAx] lt w (pw b d))
    (eq : Γ ⊢[PRAAx] matEq (matSub (column d b v) Z d one)
      (matSub (column d b w) Z d one) d one) :
    Γ ⊢[PRAAx] v ≐ w := by
  unfold matSub at eq
  exact column_injective hb hv hw (matAdd_cancel_right eq)

#print axioms column_injective
#print axioms translate_injective

end LeanProofs.IPRA.Analysis.RationalDigitColumns
