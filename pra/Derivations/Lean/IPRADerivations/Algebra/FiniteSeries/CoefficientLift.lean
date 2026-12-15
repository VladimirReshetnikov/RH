import IPRADerivations.Algebra.FiniteSeries.NilpotentUnit
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Foundations.DyadicGain

/-! # Lift a root of unity across an error divisible by p

Raising to (p^k)^k removes such an error modulo p^k. The argument
works for an arbitrary exponent m and a nonminimal period. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

section
variable [ModularCoefficients]

theorem coeff_power_near_unit (q F R S A V t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eq : Γ ⊢[PRAAx] A ≐ coeffAdd q F (coeffUnit q F R S) V)
    (nil : Γ ⊢[PRAAx] coeffPower q F R S V (pw two t) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffPower q F R S A (pw q t) ≐ coeffUnit q F R S := by
  let U := coeffUnit q F R S
  let B := coeffMul q F R S U V
  have sq := unit_square q F R S hq hF hR
  have fix : Γ ⊢[PRAAx] coeffMul q F R S U B ≐ B :=
    (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (mul_pair_congr _ _ _ _ sq (.eqRefl _))
  have zero : Γ ⊢[PRAAx] coeffPower q F R S B (pw two t) ≐ coeffZero q F :=
    (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) nil).eqTrans (empty_product _ _ _ _ _))
  refine (coeff_power_unit _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_unit_power _ _ _ _ (pw q t) hq hF hR).eqSymm (.eqRefl _)).eqTrans ?_
  refine (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (coeff_power_congr _ _ _ _ ?_ (.eqRefl _)).eqTrans (coeff_nilpotent_period _ _ _ _ _ _ hq hF hR fix zero)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) eq).eqTrans
    ((mul_add_vec _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans (sum_congr _ _ sq (.eqRefl _)))

theorem coeff_principal_period (p k F R S A V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (eq : Γ ⊢[PRAAx] A ≐ coeffAdd (pw p k) F (coeffUnit (pw p k) F R S) (coeffScale (pw p k) F p V)) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffPower q F R S A (pw q k) ≐ coeffUnit q F R S :=
  coeff_power_near_unit _ _ _ _ _ _ _ (le_trans hp (le_base_pw hk)) hF hR eq
    (coeff_multiple_nilpotent _ _ _ _ _ _ _ hp hk hF hR (Foundations.DyadicGain.amplitude_absorb k))

end

def coeffLift (p k F R S Z : PTm n) :=
  coeffPower (pw p k) F R S Z (pw (pw p k) k)
omit [Coefficients] in
ipra_subst coeffLift [subst_coeffPower,pw]

theorem coeff_lift_power (p k F R S Z i : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] coeffPower (pw p k) F R S (coeffLift p k F R S Z) i ≐
      coeffLift p k F R S (coeffPower (pw p k) F R S Z i) :=
  coeff_power_commute _ _ _ _ Z _ i hq hF hR

variable [ModularCoefficients]

theorem coeff_lift_period (p k F R S Z m V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (eq : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z m ≐
      coeffAdd (pw p k) F (coeffUnit (pw p k) F R S) (coeffScale (pw p k) F p V)) :
    Γ ⊢[PRAAx] coeffPower (pw p k) F R S (coeffLift p k F R S Z) m ≐ coeffUnit (pw p k) F R S := by
  have hq := le_trans hp (le_base_pw hk)
  refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm _ _)).eqTrans ?_
  exact (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans (coeff_principal_period _ _ _ _ _ _ _ hp hk hF hR eq)

#print axioms coeff_power_near_unit
#print axioms coeff_principal_period
#print axioms coeff_lift_power
#print axioms coeff_lift_period

end LeanProofs.IPRA.Algebra.FiniteSeries
