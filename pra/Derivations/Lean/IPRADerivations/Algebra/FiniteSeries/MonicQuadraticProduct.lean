import IPRADerivations.Algebra.FiniteSeries.QuadraticProduct
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # Multiplication at a square root of a negative scalar in a monic quotient -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)

variable [Coefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_quadratic_product (q F R S δ B G H K L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (sq : Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffNeg q F (coeffScale q F δ (basis q F zero))) :
    let add := coeffAdd q F
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (add G (mul B H)) (add K (mul B L)) ≐
      add (add (mul G K) (coeffScale q F (pred q * δ) (mul H L))) (mul B (add (mul G L) (mul H K))) := by
  let : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  refine coeff_quadratic_product_of_square q F R S (pred q * δ) B G H K L hq hF hR (sq.eqTrans ?_)
  exact (scale_mul _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (scalar_right_congr _ _ _ (unit_basis _ _ _ _ hq hF hR).eqSymm)

#print axioms monic_quadratic_product

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
