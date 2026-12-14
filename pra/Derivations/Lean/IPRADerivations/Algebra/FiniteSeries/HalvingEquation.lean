import IPRADerivations.Algebra.FiniteSeries.HalfPrefix

/-! # Linear equations with an exceptional factor of two

Multiplying a doubled equation by the inverse of two recovers the
normalized input. The other scalar can have common factors with
the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem coeff_half_double (q F A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] coeffScale q F (halfUnit q) (coeffAdd q F A A) ≐ coeffScale q F one A :=
  (scalar_sum_vec _ _ _ _ _ hq).eqTrans (coeff_double_half _ _ _ hq odd)

theorem coeff_half_scaled (q F R S c C H B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one)
    (eq : Γ ⊢[PRAAx] coeffAdd q F B B ≐ coeffScale q F c (coeffMul q F R S C H)) :
    Γ ⊢[PRAAx] coeffScale q F c (coeffMul q F R S C (coeffScale q F (halfUnit q) H)) ≐
      coeffScale q F one B := by
  refine (scalar_right_congr _ _ _ (coeff_scalar_right _ _ _ _ _ _ _ hq hF)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [mul_comm c (halfUnit q)] using [subst_coeffScale]
  refine (scale_mul _ _ _ _ _ hq).eqSymm.eqTrans ?_
  exact (scalar_right_congr _ _ _ eq.eqSymm).eqTrans (coeff_half_double _ _ _ hq odd)

#print axioms coeff_half_double
#print axioms coeff_half_scaled

end LeanProofs.IPRA.Algebra.FiniteSeries
