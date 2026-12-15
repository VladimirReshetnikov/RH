import IPRADerivations.Algebra.FiniteSeries.Coefficients

/-! # Distribute a scalar across the two factors of a coefficient product

A product of scalars on the right factor can be split between the
left factor and the output. This transfer works even when a scalar
is a zero divisor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_scalar_pair (q F R S a b A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F a A) (coeffScale q F b B) ≐
      coeffScale q F a (coeffScale q F b (coeffMul q F R S A B)) := by
  ipra_rw [coeff_scalar_left _ _ _ _ _ _ _ hq,coeff_scalar_right _ _ _ _ _ _ _ hq hF]
    using [subst_coeffScale]

theorem coeff_scale_product (q F R S a b A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F a A) (coeffScale q F b B) ≐
      coeffScale q F (a*b) (coeffMul q F R S A B) := by
  refine (coeff_scalar_pair _ _ _ _ _ _ _ _ hq hF).eqTrans ?_
  exact scale_mul _ _ _ _ _ hq

theorem coeff_scale_transfer (q F R S a b A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffScale q F (a*b) B) ≐
      coeffScale q F a (coeffMul q F R S (coeffScale q F b A) B) := by
  ipra_rw [coeff_scalar_right _ _ _ _ _ _ _ hq hF,coeff_scalar_left _ _ _ _ _ _ _ hq]
    using [subst_coeffScale]
  exact (scale_mul _ _ _ _ _ hq).eqSymm

#print axioms coeff_scalar_pair
#print axioms coeff_scale_product
#print axioms coeff_scale_transfer

end LeanProofs.IPRA.Algebra.FiniteSeries
