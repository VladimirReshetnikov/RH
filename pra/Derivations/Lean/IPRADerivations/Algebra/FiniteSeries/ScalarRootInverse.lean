import IPRADerivations.Algebra.FiniteSeries.ScalarUnits
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # Inverting a coefficient with an invertible scalar power -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_power_inverse)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_root_inverse (q F R S z i b c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S z (succ i) ≐ coeffScale q F b (coeffUnit q F R S))
    (inv : Γ ⊢[PRAAx] rem (c*b) q ≐ one) :
    let w := coeffScale q F c (coeffPower q F R S z i)
    Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (scalar_right_congr _ _ _ ((coeff_power_succ _ _ _ _ _ _).eqSymm.eqTrans root)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ pos).eqTrans ((coeff_scale_rem _ _ _ _ pos).eqTrans ?_)
  ipra_rw [inv] using [subst_coeffScale]
  exact coeff_unit_one _ _ _ _ hq hF hR

theorem prime_power_root_inverse (p k F R S z i b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S z (succ i) ≐
      coeffScale (pw p k) F b (coeffUnit (pw p k) F R S))
    (hb : Γ ⊢[PRAAx] neg (dvd p b)) :
    let q := pw p k
    let w := coeffScale q F (primePowerInverse p k b) (coeffPower q F R S z i)
    Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S :=
  scalar_root_inverse _ _ _ _ _ _ _ _ (le_trans hp.andE₁ (le_base_pw hk)) hF hR root
    (prime_power_inverse _ _ _ hp hk hb)

#print axioms scalar_root_inverse
#print axioms prime_power_root_inverse

end LeanProofs.IPRA.Algebra.FiniteSeries
