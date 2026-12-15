import IPRADerivations.Algebra.FiniteSeries.PrimitiveProduct
import IPRADerivations.Algebra.FiniteSeries.LiftNormSeparator
import IPRADerivations.Algebra.FiniteSeries.PrimitiveLift

/-! # Primitive quadratic lifts from a scalar norm and a norm-one power

A primitive inverse norm accounts for the p−1 part. Only the p+1
test for the (p−1)-st power uses the coefficient algebra. It may
be checked before lifting. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_lift_primitive_norm (p k F R S Z c V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hc : Γ ⊢[PRAAx] neg (dvd p c))
    (seed : Γ ⊢[PRAAx] inverseNormResidue p k F R S Z c V)
    (scalar : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pred p)) ⟶ neg (var 0 ≐ zero) ⟶
      neg (rem (pw (Syn.shift c) (var 0)) (Syn.shift p) ≐ one)))
    (unit : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffPower (pw p k) F R S Z (pred p)) (succ p)) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffLift p k F R S Z) (pred (pw p two)) := by
  let A := coeffLift p k F R S Z
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have size := (pred_square_factor p (le_trans Common.one_le_two hp.andE₁)).eqTrans
    (mul_comm (succ p) (pred p))
  have pos := Common.le_of_lt_succ (le_congr (.eqRefl _) (Euler.N_pos hp.andE₁) hp.andE₁)
  have period := coeff_lift_square_period p k F R S Z c V hp hk hF hR hc seed
  ipra_rw [size] using [subst_primitiveResidue]
  refine primitive_residue_product _ _ _ _ _ A _ _ hp.andE₁ hk hF hR pos
    ((coeff_power_congr _ _ _ _ (.eqRefl _) size.eqSymm).eqTrans period) ?_ ?_
  · have inv := coeff_lift_inverse_norm p k F R S Z c V hp hk hF hR hc seed
    refine primitive_residue_of_power _ _ _ _ _ _ _ (pred (pred (pw p two))) hp.andE₁ hk hF hR ?_
    ipra_rw [inv] using [subst_primitiveResidue]
    exact prime_lift_primitive_residue _ _ _ _ _ _ _ hp hk hF hR scalar
  · ipra_rw [coeff_lift_power p k F R S Z (pred p) hq hF hR] using [subst_primitiveResidue]
    exact coeff_lift_primitive _ _ _ _ _ _ _ hp hk hF hR unit

#print axioms coeff_lift_primitive_norm

end LeanProofs.IPRA.Algebra.FiniteSeries
