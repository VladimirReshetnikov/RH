import IPRADerivations.Algebra.DividedPowers.GaussianRows
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Explicit coefficients of the Gaussian correction

The odd rows vanish. Row 2j is (−e)^j scaled by the product
1 · 3 · … · (2j−1), using the empty product for row zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem gaussian_row_odd (q F R S e j : PTm n) :
    Γ ⊢[PRAAx] gaussianRow q F R S e (succ (j+j)) ≐ coeffZero q F := by
  ipra_induct j using [subst_gaussianRow,subst_coeffZero]
  · ipra_rw [add_zero] using [subst_gaussianRow]
    exact gaussian_row_one _ _ _ _ _
  · ipra_step [ih] using [subst_gaussianRow,subst_coeffZero]
    ipra_rw [add_succ,succ_add,gaussian_row_step,ih,empty_product,scalar_zero_vec,scalar_zero_vec]
      using [subst_gaussianRow,subst_coeffScale,subst_coeffMul]

private theorem gaussian_factor (q F R S e a b V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffScale q F (pred q) (coeffScale q F b
      (coeffMul q F R S e (coeffScale q F a V))) ≐
      coeffScale q F (a*b) (coeffMul q F R S V (coeffScale q F (pred q) e)) := by
  ipra_rw [coeff_mul_comm _ _ _ _ e _ hq hF,coeff_scalar_left _ _ _ _ _ _ _ hq,
    coeff_scalar_right _ _ _ _ _ _ _ hq hF,scale_mul _ _ b a _ hq,mul_comm b a,
    scale_mul _ _ (pred q) (a*b) _ hq,mul_comm (pred q) (a*b),scale_mul _ _ (a*b) (pred q) _ hq]
    using [subst_coeffScale,subst_coeffMul]

omit [Coefficients] in
private theorem odd_product_succ (j : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (succ (var 0 + var 0))) (succ j) zero ≐
      ap2 (prodF (succ (var 0 + var 0))) j zero * succ (j+j) := by
  refine (prod_succ _ _ _).eqTrans (congrMul (.eqRefl _) ?_)
  simp
  exact .eqRefl _

theorem gaussian_row_even (q F R S e j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] gaussianRow q F R S e (j+j) ≐
      coeffScale q F (ap2 (prodF (succ (var 0 + var 0))) j zero)
        (coeffPower q F R S (coeffScale q F (pred q) e) j) := by
  ipra_induct j using [subst_gaussianRow,subst_coeffScale,subst_coeffPower]
  · ipra_rw [add_zero,gaussian_row_zero,prod_zero,coeff_power_zero]
      using [subst_gaussianRow,subst_coeffScale]
    exact (coeff_unit_one _ _ _ _ hq hF hR).eqSymm
  · ipra_step [ih] with [hq,hF] using [subst_gaussianRow,subst_coeffScale,subst_coeffPower]
    ipra_rw [add_succ,succ_add,gaussian_row_step,ih,odd_product_succ,coeff_power_succ]
      using [subst_gaussianRow,subst_coeffScale,subst_coeffMul]
    exact gaussian_factor _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF

#print axioms gaussian_row_odd
#print axioms gaussian_row_even

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
