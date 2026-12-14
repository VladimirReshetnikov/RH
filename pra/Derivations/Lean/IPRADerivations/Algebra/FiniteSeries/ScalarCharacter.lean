import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct

/-! # Transport a scalar character into a coefficient algebra

The representatives on the two sides of a congruence may be
different. Multiplication and powers are computed after scaling
the coefficient unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def coeffScalar (q F R S a : PTm n) := coeffScale q F a (coeffUnit q F R S)
omit [Coefficients] in
ipra_subst coeffScalar [subst_coeffScale,subst_coeffUnit]

theorem coeff_scalar_power (q F R S a m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffScalar q F R S a) m ≐ coeffScalar q F R S (pw a m) :=
  coeff_power_scaled_unit _ _ _ _ _ _ hq hF hR

theorem coeff_scalar_mul (q F R S a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScalar q F R S a) (coeffScalar q F R S b) ≐
      coeffScalar q F R S (a*b) :=
  (coeff_scale_product _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (scalar_right_congr _ _ _ (unit_square _ _ _ _ hq hF hR))

variable [ModularCoefficients]

theorem coeff_scalar_congr (q F R S a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (res : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] coeffScalar q F R S a ≐ coeffScalar q F R S b := by
  refine (coeff_scale_rem _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ hq).eqSymm)
  ipra_rw [res] using [subst_coeffScale]

theorem coeff_scalar_of_one (q F R S a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (res : Γ ⊢[PRAAx] rem a q ≐ one) :
    Γ ⊢[PRAAx] coeffScalar q F R S a ≐ coeffUnit q F R S := by
  refine (coeff_scale_rem _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  ipra_rw [res] using [subst_coeffScale]
  exact coeff_unit_one _ _ _ _ hq hF hR

theorem coeff_scalar_character (q F R S a b j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (res : Γ ⊢[PRAAx] rem (pw a j * b) q ≐ one) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S (coeffScalar q F R S a) j)
      (coeffScalar q F R S b) ≐ coeffUnit q F R S :=
  (mul_pair_congr _ _ _ _ (coeff_scalar_power _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
    ((coeff_scalar_mul _ _ _ _ _ _ hq hF hR).eqTrans (coeff_scalar_of_one _ _ _ _ _ hq hF hR res))

#print axioms coeff_scalar_power
#print axioms coeff_scalar_mul
#print axioms coeff_scalar_congr
#print axioms coeff_scalar_of_one
#print axioms coeff_scalar_character

end LeanProofs.IPRA.Algebra.FiniteSeries
