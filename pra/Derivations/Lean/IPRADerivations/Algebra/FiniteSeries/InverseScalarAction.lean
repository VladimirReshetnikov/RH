import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Cancel a scalar through a product of coefficients

The multiplier and its inverse only have to agree modulo the
coefficient modulus. The last identity assumes the unit acts
exactly on the selected coefficient, allowing noncanonical codes. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem coeff_inverse_scale (p F c a A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (inv : Γ ⊢[PRAAx] rem (a*c) p ≐ one) :
    Γ ⊢[PRAAx] coeffScale p F c (coeffScale p F a A) ≐ coeffScale p F one A := by
  refine (scale_mul _ _ _ _ _ hp).eqTrans ((coeff_scale_rem _ _ _ _ hp).eqTrans ?_)
  ipra_rw [mul_comm c a,inv] using [subst_coeffScale]

theorem coeff_inverse_unit_product (p F R S c a b A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] le one F)
    (inv : Γ ⊢[PRAAx] rem (a*c) p ≐ one)
    (fixed : Γ ⊢[PRAAx] coeffMul p F R S (coeffUnit p F R S) A ≐ A) :
    Γ ⊢[PRAAx] coeffScale p F c (coeffMul p F R S
      (coeffScale p F a A) (coeffScale p F b (coeffUnit p F R S))) ≐ coeffScale p F b A := by
  refine (scalar_right_congr _ _ _ (coeff_scalar_left _ _ _ _ _ _ _ hp)).eqTrans ?_
  refine (coeff_inverse_scale _ _ _ _ _ hp inv).eqTrans ((one_product _ _ _ _ _ _ hp).eqTrans ?_)
  refine (coeff_scalar_right _ _ _ _ _ _ _ hp hF).eqTrans ?_
  exact scalar_right_congr _ _ _ ((coeff_mul_comm _ _ _ _ _ _ hp hF).eqTrans fixed)

#print axioms coeff_inverse_scale
#print axioms coeff_inverse_unit_product

end LeanProofs.IPRA.Algebra.FiniteSeries
