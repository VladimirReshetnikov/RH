import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularInverse

/-! # A singular square matrix stays singular under right multiplication

A right inverse of the product gives a right inverse of its left
factor. Only products need to be in the packed range. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m Z Y : PTm n}

theorem frameTest_left_factor (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] frameTest p m m (mul p m m m Z Y) ≐ one) :
    Γ ⊢[PRAAx] frameTest p m m Z ≐ one := by
  have u := le_trans Common.one_le_two hp
  have inv := reverse_inverse hp (mul_lt _ _ _ _ _ u) (frameInverse_spec h).andE₂
  have right := (mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans inv
  exact frameTest_of (mul_lt _ _ _ _ _ u) (reverse_inverse hp (mul_lt _ _ _ _ _ u) right)

theorem frameTest_singular_right (Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hz : Γ ⊢[PRAAx] frameTest p m m Z ≐ zero) :
    Γ ⊢[PRAAx] frameTest p m m (mul p m m m Z Y) ≐ zero := by
  ipra_cases (frameTest_cases p m m (mul p m m m Z Y)) as [off,on] with [hp,hz]
  · exact off
  exact one_ne_zero _ ((frameTest_left_factor hp on).eqSymm.eqTrans hz)

#print axioms frameTest_left_factor
#print axioms frameTest_singular_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
