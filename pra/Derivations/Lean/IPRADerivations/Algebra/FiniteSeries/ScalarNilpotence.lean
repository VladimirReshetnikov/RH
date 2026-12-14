import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct

/-! # Nilpotent coefficients at a prime power modulus

A multiple of p vanishes after k factors modulo p^k. This
argument only uses the lower bound on p. A square factor
contributes twice the exponent even for an unreduced input. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_power_scaled (q F R S a V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffScale q F a V) i ≐
      coeffScale q F (pw a i) (coeffPower q F R S V i) := by
  ipra_induct i using [subst_coeffPower,subst_coeffScale,pw]
  · refine (coeff_power_zero _ _ _ _ _).eqTrans ?_
    ipra_rw [pw_zero,coeff_power_zero] using [subst_coeffScale]
    exact (coeff_unit_one _ _ _ _ hq hF hR).eqSymm
  · ipra_step [ih] with [hq,hF] using [subst_coeffPower,subst_coeffScale,pw]
    ipra_rw [coeff_power_succ,ih,pw_succ,coeff_power_succ] using [subst_coeffMul,subst_coeffScale]
    exact coeff_scale_product _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF

theorem coeff_square_nilpotent (q F R S V B j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (nil : Γ ⊢[PRAAx] coeffPower q F R S V (two*j) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffMul q F R S (coeffMul q F R S V V) B) j ≐
      coeffZero q F := by
  have index : Γ ⊢[PRAAx] j+j ≐ two*j := by ipra_ring
  refine (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ ?_ (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
  refine (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) index).eqTrans nil)

variable [ModularCoefficients]

theorem coeff_multiple_nilpotent (p k F R S V i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hi : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] coeffPower (pw p k) F R S (coeffScale (pw p k) F p V) i ≐
      coeffZero (pw p k) F := by
  have hq := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have factor := (congrAp2 powF (eq_add_of_le hi) (.eqRefl p)).eqTrans (pw_add _ _ _)
  exact (coeff_power_scaled _ _ _ _ _ _ _ hq hF hR).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (dvd_of_eq' (Common.pos_of_one_le pos) factor))

#print axioms coeff_power_scaled
#print axioms coeff_square_nilpotent
#print axioms coeff_multiple_nilpotent

end LeanProofs.IPRA.Algebra.FiniteSeries
