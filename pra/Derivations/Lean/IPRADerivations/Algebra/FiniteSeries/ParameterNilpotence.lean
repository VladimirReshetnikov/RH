import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence

/-! # Nilpotence of a multiple of a parameter power

If X^e is a multiple of p, every multiple of X^i vanishes to
power t modulo p^k once i*t ≥ e*k. Normalizing a coefficient code
before taking a power leaves the result unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_power_normalize (q F R S N t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffScale q F one N) t ≐ coeffPower q F R S N t := by
  have unit := coeff_power_unit q F R S N t hq hF hR
  refine (coeff_power_scaled _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  ipra_rw [pw_base_one] using [subst_coeffScale]
  exact (scalar_right_congr _ _ _ unit.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans unit)

theorem coeff_power_factor_zero (q F R S X E N i m t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (nil : Γ ⊢[PRAAx] coeffPower q F R S X m ≐ coeffZero q F)
    (factor : Γ ⊢[PRAAx] coeffScale q F one N ≐ coeffMul q F R S (coeffPower q F R S X i) E)
    (bound : Γ ⊢[PRAAx] le m (i*t)) :
    Γ ⊢[PRAAx] coeffPower q F R S N t ≐ coeffZero q F := by
  refine (coeff_power_normalize _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (coeff_power_congr _ _ _ _ factor (.eqRefl _)).eqTrans ?_
  refine (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ ?_ (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
  refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) (eq_add_of_le bound)).eqTrans ?_
  refine (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ nil (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

variable [ModularCoefficients]

theorem coeff_parameter_nilpotent (p k F R S X e U : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U) :
    Γ ⊢[PRAAx] coeffPower (pw p k) F R S X (e*k) ≐ coeffZero (pw p k) F := by
  have pos := le_trans Common.one_le_two hq
  refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (coeff_power_congr _ _ _ _ root (.eqRefl _)).eqTrans ?_
  exact (coeff_power_scaled _ _ _ _ _ _ _ hq hF hR).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ pos
      (dvd_of_eq' (Common.pos_of_one_le pos) (Common.mul_one_right _).eqSymm))

#print axioms coeff_power_normalize
#print axioms coeff_power_factor_zero
#print axioms coeff_parameter_nilpotent

end LeanProofs.IPRA.Algebra.FiniteSeries
