import IPRADerivations.Algebra.FiniteSeries.HalfPrefix
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Halving in a coefficient algebra of odd modulus

Doubling the half returns the normalized input. Products and
powers are already normalized, including the zeroth power. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit twice_half_mod odd_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def halfVector (q F A : PTm n) := coeffScale q F (halfUnit q) A
omit [Coefficients] in
ipra_subst halfVector [subst_coeffScale,subst_halfUnit]

variable [ModularCoefficients]

theorem twice_half_vector (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] coeffScale q F two (halfVector q F A) ≐ coeffScale q F one A := by
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  refine (coeff_scale_rem _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ hq).eqSymm)
  ipra_rw [twice_half_mod q hq odd] using [subst_coeffScale]

theorem add_halves (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] coeffAdd q F (halfVector q F A) (halfVector q F A) ≐ coeffScale q F one A :=
  coeff_double_half q F A hq odd

theorem add_half_products (p k F R S A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    let q := pw p k
    let x := coeffMul q F R S A B
    Γ ⊢[PRAAx] coeffAdd q F (halfVector q F x) (halfVector q F x) ≐ x :=
  (add_halves _ _ _ (pw_one_le hp k) (odd_power p k odd)).eqTrans
    (one_product _ _ _ _ _ _ (pw_one_le hp k))

theorem add_half_powers (q F R S X i : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let x := coeffPower q F R S X i
    Γ ⊢[PRAAx] coeffAdd q F (halfVector q F x) (halfVector q F x) ≐ x := by
  have pos := le_trans Common.one_le_two hq
  have unit := coeff_power_unit q F R S X i hq hF hR
  refine (add_halves _ _ _ pos odd).eqTrans ?_
  exact (scalar_right_congr _ _ _ unit.eqSymm).eqTrans ((one_product _ _ _ _ _ _ pos).eqTrans unit)

#print axioms subst_halfVector
#print axioms twice_half_vector
#print axioms add_halves
#print axioms add_half_products
#print axioms add_half_powers

end LeanProofs.IPRA.Algebra.FiniteSeries
