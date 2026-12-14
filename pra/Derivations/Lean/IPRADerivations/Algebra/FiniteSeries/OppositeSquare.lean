import IPRADerivations.Algebra.FiniteSeries.RescaleProduct

/-! # Squaring a signed multiple of a power

Group the two powers of X and use one of the two minus signs to recover
V. The other sign survives after multiplying U and V. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem opposite_square (q F R S p X I U V b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (relation : Γ ⊢[PRAAx] coeffPower q F R S X (I+I) ≐ coeffScale q F p U)
    (sign : Γ ⊢[PRAAx] V ≐ coeffScale q F (pred q) (coeffMul q F R S b b)) :
    let P := coeffMul q F R S (coeffPower q F R S X I) (coeffScale q F (pred q) b)
    Γ ⊢[PRAAx] coeffMul q F R S P P ≐
      coeffScale q F (pred q) (coeffScale q F p (coeffUnit q F R S)) := by
  have pos := le_trans Common.one_le_two hq
  let c := coeffScale q F (pred q) b
  have sq : Γ ⊢[PRAAx] coeffMul q F R S c c ≐ coeffScale q F (pred q) V :=
    (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _
      ((coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans sign.eqSymm))
  have power := (coeff_power_add q F R S X I I hq hF hR).eqSymm.eqTrans relation
  refine (coeff_mul_interchange _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ power sq).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans ?_
  exact scalar_right_congr _ _ _ ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ inv))

#print axioms opposite_square

end LeanProofs.IPRA.Algebra.FiniteSeries
