import IPRADerivations.Algebra.FiniteSeries.OppositeUnits
import IPRADerivations.Algebra.FiniteSeries.RescaleProduct

/-! # Signed powers and opposite squares

Given an inverse pair J B = 1, choosing P = X^I (−B) gives the
signed relation P J + X^I = 0. The unit fixes P because it fixes
every power, even for an arbitrary code X. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_signed_power (q F R S J B X I : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S J B ≐ coeffUnit q F R S) :
    let Y := coeffPower q F R S X I
    let P := coeffMul q F R S Y (coeffScale q F (pred q) B)
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) P ≐ P ⋏
      coeffAdd q F (coeffMul q F R S P J) Y ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  have unit := coeff_power_unit q F R S X I hq hF hR
  have norm := (scalar_right_congr _ _ one unit.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans unit)
  have rev := (coeff_mul_comm _ _ _ _ B J pos hF).eqTrans inv
  refine .andI ((coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ unit (.eqRefl _))) ?_
  refine (add_comm_vec _ _ _ _).eqTrans (Prf.eqTrans ?_ (coeff_add_inverse _ _ _ pos norm))
  refine sum_congr _ _ (.eqRefl _) ((coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ rev))).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans
    (scalar_right_congr _ _ _ ((coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans unit))

theorem coeff_opposite_squares (q F R S J B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S J B ≐ coeffUnit q F R S) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (coeffScale q F (pred q) (mul J J)) (coeffScale q F (pred q) (mul B B)) ≐
      coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (coeff_opposite_units _ _ _ _ _ _ pos hF ?_)
  exact (coeff_mul_interchange _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    ((mul_pair_congr _ _ _ _ inv inv).eqTrans (unit_square _ _ _ _ hq hF hR))

#print axioms coeff_signed_power
#print axioms coeff_opposite_squares

end LeanProofs.IPRA.Algebra.FiniteSeries
