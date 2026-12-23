import IPRADerivations.Algebra.FiniteSeries.RootPowerBlocks

/-! # The D-th power of a parameter block

For X^D = pU, raising X^r U^t to D leaves p^r times a unit. This
retains the exact loss even if the quotient algebra has zero divisors. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem parameter_part_power (q F R S p D X U V t r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    let P := coeffPower q F R S
    Γ ⊢[PRAAx] coeffMul q F R S (P (parameterPart q F R S X U t r) D)
      (P V (r + t*D)) ≐ coeffScale q F (pw p r) (coeffUnit q F R S) := by
  intro P
  have pos := le_trans Common.one_le_two hq
  have x := (coeff_power_mul q F R S X r D hq hF hR).eqSymm.eqTrans
    (coeff_root_power q F R S p D U X r hq hF hR root)
  have u := (coeff_power_mul q F R S U t D hq hF hR).eqSymm
  have power : Γ ⊢[PRAAx] P (parameterPart q F R S X U t r) D ≐
      coeffScale q F (pw p r) (P U (r + t*D)) :=
    (coeff_power_product q F R S _ _ D hq hF hR).eqTrans
      ((mul_pair_congr _ _ _ _ x u).eqTrans ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
        (scalar_right_congr _ _ _ (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqSymm)))
  refine (mul_pair_congr _ _ _ _ power (.eqRefl _)).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_
  exact scalar_right_congr _ _ _ (unit_pair_power _ _ _ _ _ _ _ hq hF hR inv)

/-- Raise a cleared comparison to D and remove the remaining unit. -/
theorem parameter_part_comparison (q F R S p D X U V t r a b Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (eq : Γ ⊢[PRAAx] coeffScale q F a (parameterPart q F R S X U t r) ≐ coeffScale q F b Y) :
    let P := coeffPower q F R S
    Γ ⊢[PRAAx] coeffScale q F (pw a D * pw p r) (coeffUnit q F R S) ≐
      coeffScale q F (pw b D) (coeffMul q F R S (P Y D) (P V (r + t*D))) := by
  intro P
  have pos := le_trans Common.one_le_two hq
  have power := (coeff_power_scaled q F R S a (parameterPart q F R S X U t r) D hq hF hR).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ eq (.eqRefl _)).eqTrans (coeff_power_scaled _ _ _ _ _ _ _ hq hF hR))
  have part := parameter_part_power q F R S p D X U V t r hq hF hR root inv
  refine (scale_mul _ _ _ _ _ pos).eqSymm.eqTrans ((scalar_right_congr _ _ _ part.eqSymm).eqTrans ?_)
  refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ power (.eqRefl _)).eqTrans (coeff_scalar_left _ _ _ _ _ _ _ pos)

#print axioms parameter_part_power
#print axioms parameter_part_comparison

end LeanProofs.IPRA.Algebra.FiniteSeries
