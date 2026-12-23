import IPRADerivations.Algebra.FiniteSeries.CoprimePowers
import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift

/-! # Inversion of roots of unity and negation of square roots

For a root of positive period D the power D−1 gives an explicit inverse
and retains separation. Negating both factors preserves any product. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {q F R S W D : PTm n}

theorem coeff_inverse_of_period (hD : Γ ⊢[PRAAx] le one D)
    (period : Γ ⊢[PRAAx] coeffPower q F R S W D ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S W (pred D)) W ≐ coeffUnit q F R S := by
  ipra_rw [Common.pos_of_one_le hD,coeff_power_succ] at period using [subst_coeffPower]
  exact period

theorem separated_inverse_powers (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (sep : Γ ⊢[PRAAx] separatedPowers q F R S W D) :
    Γ ⊢[PRAAx] separatedPowers q F R S (coeffPower q F R S W (pred D)) D := by
  have split : Γ ⊢[PRAAx] D ≐ one + pred D * one := by
    refine (Common.pos_of_one_le hD).eqTrans ?_
    ipra_ring
  exact separated_powers_of_coprime hq hF hR hD sep
    (Gcd.coprime_symm (Gcd.coprime_of_one_add_mul split))

theorem coeff_mul_neg_neg [ModularCoefficients] (R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffNeg q F A) (coeffNeg q F B) ≐ coeffMul q F R S A B :=
  (coeff_mul_neg_left _ _ _ _ _ _ hq).eqTrans
    ((coeffNeg_congr _ _ (coeff_mul_neg_right _ _ _ _ _ _ hq hF)).eqTrans
      (coeff_neg_neg_of_red _ _ _ hq (one_product _ _ _ _ _ _ hq)))

#print axioms coeff_inverse_of_period
#print axioms separated_inverse_powers
#print axioms coeff_mul_neg_neg

end LeanProofs.IPRA.Algebra.FiniteSeries
