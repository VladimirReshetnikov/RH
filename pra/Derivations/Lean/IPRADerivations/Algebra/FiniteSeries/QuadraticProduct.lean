import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift

/-! # Multiplication in quadratic coordinates

Expand (G + B H)(K + B L) and reduce the B² term by a scalar relation.
The identity also holds on unreduced input vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [UnitalCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_quadratic_product_of_square (q F R S c B G H K L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (sq : Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F c (coeffUnit q F R S)) :
    let add := coeffAdd q F
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (add G (mul B H)) (add K (mul B L)) ≐
      add (add (mul G K) (coeffScale q F c (mul H L))) (mul B (add (mul G L) (mul H K))) := by
  intro add mul
  have pos := le_trans Common.one_le_two hq
  have high : Γ ⊢[PRAAx] mul (mul B H) (mul B L) ≐ coeffScale q F c (mul H L) :=
    (coeff_mul_pair_swap q F R S B H B L hq hF hR).eqTrans
      ((mul_pair_congr _ _ _ _ sq (.eqRefl _)).eqTrans
        (coeff_scale_eq_mul_scaled_unit _ _ _ _ _ _ hq hF hR).eqSymm)
  refine (add_mul_vec _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ (mul_add_vec _ _ _ _ _ _ _ pos)
    ((mul_add_vec _ _ _ _ _ _ _ pos).eqTrans (add_comm_vec _ _ _ _))).eqTrans ?_
  refine (coeff_add_interchange _ _ _ _ _ _ pos).eqTrans ?_
  refine sum_congr _ _ (sum_congr _ _ (.eqRefl _) high) ?_
  exact (sum_congr _ _ (coeff_mul_assoc_swap12 _ _ _ _ _ _ _ hq hF hR)
    (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)).eqTrans (mul_add_vec _ _ _ _ _ _ _ pos).eqSymm

theorem coeff_quadratic_product [ModularCoefficients] (q F R S δ B G H K L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (sq : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S B B)
      (coeffScale q F δ (coeffUnit q F R S)) ≐ coeffZero q F) :
    let add := coeffAdd q F
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (add G (mul B H)) (add K (mul B L)) ≐
      add (add (mul G K) (coeffScale q F (pred q * δ) (mul H L))) (mul B (add (mul G L) (mul H K))) := by
  have pos := le_trans Common.one_le_two hq
  refine coeff_quadratic_product_of_square q F R S (pred q * δ) B G H K L hq hF hR ?_
  refine (coeff_sub_of_add _ _ _ _ _ pos (one_product _ _ _ _ _ _ pos)
    (coeff_scale_one_scale _ _ _ _ pos) sq).eqTrans ?_
  exact (zero_scalar _ _ _ _ pos).eqTrans (scale_mul _ _ _ _ _ pos)

#print axioms coeff_quadratic_product_of_square
#print axioms coeff_quadratic_product

end LeanProofs.IPRA.Algebra.FiniteSeries
