import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! Reducing exponents for a root of unity in the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- At a carry, both powers return to the unit. This also covers modulus zero,
for which the remainder never wraps. -/
theorem root_power_rem (p F R S Z m k : PTm n)
    (hz : Γ ⊢[PRAAx] coeffPower p F R S Z m ≐ coeffUnit p F R S) :
    Γ ⊢[PRAAx] coeffPower p F R S Z k ≐ coeffPower p F R S Z (rem k m) := by
  ipra_induct k using [subst_coeffPower,rem]
  · exact coeff_power_congr _ _ _ _ (.eqRefl _) (rem_zero _).eqSymm
  · ipra_step [ih] with [hz] using [subst_coeffPower,subst_coeffUnit,rem]
    ipra_scope i sh Δ shifting [m]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ((mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans ?_)
    refine (coeff_power_succ _ _ _ _ _ _).eqSymm.eqTrans ?_
    ipra_cases (eq_or_ne (succ (rem i m')) m') as [carry,next] with [hz]
    · have reset := (Division.div_mod_succ_carry (eqb_of_eq carry)).andE₂
      ipra_rw [carry,hz,reset,coeff_power_zero] using [subst_coeffPower]
    · exact coeff_power_congr _ _ _ _ (.eqRefl _)
        (Division.div_mod_succ_no_carry (eqb_of_ne next)).andE₂.eqSymm

theorem root_power_period (p F R S Z m k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hz : Γ ⊢[PRAAx] coeffPower p F R S Z m ≐ coeffUnit p F R S) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffPower p F R S Z k) m ≐ coeffUnit p F R S := by
  ipra_rw [(coeff_power_mul p F R S Z k m hp hF hR).eqSymm,mul_comm k m,
    coeff_power_mul p F R S Z m k hp hF hR,hz] using [subst_coeffPower]
  exact coeff_unit_power _ _ _ _ _ hp hF hR

#print axioms root_power_rem
#print axioms root_power_period

end LeanProofs.IPRA.Algebra.FiniteSeries
