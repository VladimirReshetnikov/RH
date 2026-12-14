import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct
import IPRADerivations.Algebra.FiniteSeries.OppositeUnits

/-! # Scalar units in a modular coefficient algebra

Lift a scalar inverse pair to multiples of the coefficient unit.
For a scalar P = p and a multiplier J, record the signed relation
with the product p times the opposite of J. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_unit_fixed (q F R S a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffMul q F R S U (coeffScale q F a U) ≐ coeffScale q F a U :=
  (coeff_scalar_right _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (scalar_right_congr _ _ _ (unit_square _ _ _ _ hq hF hR))

theorem scalar_unit_product (q F R S a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F a U) (coeffScale q F b U) ≐ coeffScale q F (a*b) U :=
  (coeff_scale_product _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    (scalar_right_congr _ _ _ (unit_square _ _ _ _ hq hF hR))

variable [ModularCoefficients]

theorem scalar_unit_inverse (q F R S a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] rem (a*b) q ≐ one) :
    let U := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F a U) (coeffScale q F b U) ≐ U := by
  refine (scalar_unit_product _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (coeff_scale_rem _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  ipra_rw [inv] using [subst_coeffScale]
  exact coeff_unit_one _ _ _ _ hq hF hR

theorem scalar_unit_opposite (q F R S p J : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S (coeffScale q F p U) (coeffScale q F J U))
      (coeffScale q F p (coeffScale q F (pred q * J) U)) ≐ coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  have prod := scalar_unit_product q F R S p J hq hF hR
  refine (sum_congr _ _ prod ?_).eqTrans (coeff_add_inverse _ _ _ pos ?_)
  · refine (scale_mul _ _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos).eqSymm)
    ipra_rw [show Γ ⊢[PRAAx] p * (pred q * J) ≐ pred q * (p*J) by ipra_ring] using [subst_coeffScale]
  · refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]

#print axioms scalar_unit_fixed
#print axioms scalar_unit_product
#print axioms scalar_unit_inverse
#print axioms scalar_unit_opposite

end LeanProofs.IPRA.Algebra.FiniteSeries
