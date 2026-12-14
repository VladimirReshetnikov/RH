import IPRADerivations.Algebra.FiniteSeries.ModulusError
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence

/-! # Remove a nilpotent error by iterated modulus powers

At iteration i the error raised to 2^(t−i) vanishes. This bounded
calculation works over arbitrary modular coefficient algebras. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem modulus_error_order (q F R S V t i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (nil : Γ ⊢[PRAAx] coeffPower q F R S V (pw two t) ≐ coeffZero q F)
    (hi : Γ ⊢[PRAAx] le i t) :
    Γ ⊢[PRAAx] coeffPower q F R S (modulusError q F R S V i) (pw two (monus t i)) ≐ coeffZero q F := by
  ipra_induct_upto i using [subst_coeffPower,subst_modulusError,pw,monus]
  · exact (coeff_power_congr _ _ _ _ (modulus_error_zero _ _ _ _ _)
      (congrAp2 powF (monus_zero _) (.eqRefl _))).eqTrans nil
  · ipra_step [ih,lt] with [hq,hF,hR,hi] using [subst_coeffPower,subst_modulusError,subst_coeffZero,pw,monus]
    have dec := Common.monus_succ_of_lt (lt_of_lt_of_le lt hi)
    refine (coeff_power_congr _ _ _ _ (modulus_error_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine coeff_square_nilpotent _ _ _ _ _ _ _ hq hF hR ?_
    refine (coeff_power_congr _ _ _ _ (.eqRefl _) ?_).eqTrans ih
    exact ((congrAp2 powF dec (.eqRefl _)).eqTrans
      ((pw_succ _ _).eqTrans (mul_comm _ _))).eqSymm

theorem modulus_error_vanish (q F R S V t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V)
    (nil : Γ ⊢[PRAAx] coeffPower q F R S V (pw two t) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] modulusError q F R S V t ≐ coeffZero q F := by
  have h := modulus_error_order q F R S V t t hq hF hR nil (le_refl _)
  ipra_rw [monus_self,pw_zero] at h using [subst_coeffPower,pw]
  refine (modulus_error_fixed q F R S V t hq hF hR fix).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ (modulusError q F R S V t)).eqSymm (.eqRefl _)).eqTrans ?_
  exact (coeff_power_succ _ _ _ _ _ zero).eqSymm.eqTrans h

variable [ModularCoefficients]

theorem coeff_nilpotent_period (q F R S V t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) V ≐ V)
    (nil : Γ ⊢[PRAAx] coeffPower q F R S V (pw two t) ≐ coeffZero q F) :
    let U := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F U V) (pw q t) ≐ U := by
  have sq := unit_square q F R S hq hF hR
  refine (coeff_power_error _ _ _ _ _ _ hq hF hR fix).eqTrans ?_
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  exact (sum_congr _ _ (modulus_error_vanish _ _ _ _ _ _ hq hF hR fix nil) sq.eqSymm).eqTrans
    ((zero_add_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans sq)

#print axioms modulus_error_order
#print axioms modulus_error_vanish
#print axioms coeff_nilpotent_period

end LeanProofs.IPRA.Algebra.FiniteSeries
