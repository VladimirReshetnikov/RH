import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution

/-! # A derivative product with zero constant term -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem binomial_zero_right (f g : PTm 2) (q F R S x y : PTm n)
    (hg : Γ ⊢[PRAAx] inst2 g zero y ≐ coeffZero q F) :
    Γ ⊢[PRAAx] binomialConvolution f g q F R S x y zero ≐ coeffZero q F := by
  unfold binomialConvolution
  ipra_rw [coeff_sum_succ,coeff_sum_zero,binomial_cross_at,monus_zero,hg,empty_product,scalar_zero_vec]
    using [subst_coeffAdd,subst_coeffScale,subst_coeffMul,subst_inst2]
  exact empty_add_empty _ _

#print axioms binomial_zero_right

end LeanProofs.IPRA.Algebra.FiniteSeries
