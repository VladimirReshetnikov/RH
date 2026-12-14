import IPRADerivations.Algebra.FiniteSeries.QuadraticRootPower

/-! # Transfer the second weight to two coefficient factors

The first coefficient has index a and valuation u. The other
factor contributes b to the exponent before the extra valuation
v is removed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_product_exchange (q F R S A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (mul A B) (mul C D) ≐ mul (mul A C) (mul B D) := by
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine Prf.eqTrans ?_ (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm
  refine mul_pair_congr _ _ _ _ (.eqRefl _) ?_
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
    (.eqRefl _)).eqTrans (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)

theorem quadratic_weight_shift_product (q F R S p ρ U a b u v A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S ρ two ≐ coeffScale q F p U)
    (hi : Γ ⊢[PRAAx] le (two*u) a) (ho : Γ ⊢[PRAAx] le (two*(u+v)) (a+b)) :
    let mul := coeffMul q F R S
    let w := quadraticWeight q F R S ρ U
    Γ ⊢[PRAAx] coeffScale q F (pw p v) (mul (w (a+b) (u+v)) (mul A B)) ≐
      mul (mul (w a u) A) (mul (coeffPower q F R S ρ b) B) := by
  refine (coeff_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (quadratic_weight_shift _ _ _ _ _ _ _ _ _ _ _ hq hF hR root hi ho)
    (.eqRefl _)).eqTrans (coeff_product_exchange _ _ _ _ _ _ _ _ hq hF hR)

#print axioms coeff_product_exchange
#print axioms quadratic_weight_shift_product

end LeanProofs.IPRA.Algebra.FiniteSeries
