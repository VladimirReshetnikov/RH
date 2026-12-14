import IPRADerivations.Algebra.FiniteSeries.OccurrenceProduct

/-! # Multiplication of reduced occurrence coefficients -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
variable [Coefficients]

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Scaling by one on either input can be omitted after taking the product.
The final coefficient may itself be displayed in reduced form. -/
theorem mul_normalized_pair (q F R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F one B) (coeffScale q F one A) ≐
      coeffScale q F one (coeffMul q F R S A B) := by
  refine (coeff_scalar_left _ _ _ _ _ _ _ hq).eqTrans ((one_product _ _ _ _ _ _ hq).eqTrans ?_)
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans ((one_product _ _ _ _ _ _ hq).eqTrans ?_)
  exact (coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans (one_product _ _ _ _ _ _ hq).eqSymm

theorem pair_coeff_normalized (c d : PTm 2) (q F R S k x y t A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hb : Γ ⊢[PRAAx] inst2 c (quo t k) x ≐ coeffScale q F one B)
    (ha : Γ ⊢[PRAAx] inst2 d (rem t k) y ≐ coeffScale q F one A) :
    Γ ⊢[PRAAx] inst2 (pairCoeff c d) t (pairData q F R S k x y) ≐
      coeffScale q F one (coeffMul q F R S A B) :=
  (pair_coeff_at _ _ _ _ _ _ _ _ _ _).eqTrans ((mul_pair_congr _ _ _ _ hb ha).eqTrans
    (mul_normalized_pair _ _ _ _ _ _ hq hF))

#print axioms mul_normalized_pair
#print axioms pair_coeff_normalized

end LeanProofs.IPRA.Algebra.FiniteSeries
