import IPRADerivations.Algebra.FiniteSeries.MixedNorm

/-! # Boundary values for the grid of mixed speeds

The rows with second index zero and one reduce to a scalar and
a scalar plus α. If α² = −δ, then the two speeds α ± δ are
obtained from the points (δ, 1) and (1, 1). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem mixed_speed_delta_one (q F R S δ α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hα : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α) :
    Γ ⊢[PRAAx] mixedSpeed q F R S δ one α ≐ coeffAdd q F (coeffScalar q F R S δ) α :=
  sum_congr _ _ (.eqRefl _) ((mul_pair_congr _ _ _ _ (coeff_unit_one _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans hα)

theorem mixed_speed_alpha_add_delta (q F R S δ α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hα : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α) :
    Γ ⊢[PRAAx] coeffAdd q F α (coeffScalar q F R S δ) ≐ mixedSpeed q F R S δ one α :=
  (add_comm_vec _ _ _ _).eqTrans (mixed_speed_delta_one _ _ _ _ _ _ hq hF hR hα).eqSymm

theorem mixed_speed_one_one (q F R S α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hα : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α) :
    Γ ⊢[PRAAx] mixedSpeed q F R S one one α ≐ coeffAdd q F (coeffUnit q F R S) α :=
  (mixed_speed_delta_one _ _ _ _ _ _ hq hF hR hα).eqTrans
    (sum_congr _ _ (coeff_unit_one _ _ _ _ hq hF hR) (.eqRefl _))

theorem coeff_one_add_mul_alpha (q F R S δ α : PTm n)
    (pos : Γ ⊢[PRAAx] le one q)
    (hα : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S δ)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffAdd q F (coeffUnit q F R S) α) α ≐
      coeffAdd q F α (coeffScale q F (pred q) (coeffScalar q F R S δ)) :=
  (add_mul_vec _ _ _ _ _ _ _ pos).eqTrans (sum_congr _ _ hα sq)

theorem mixed_speed_one_one_mul_alpha (q F R S δ α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hα : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S δ)) :
    Γ ⊢[PRAAx] coeffMul q F R S (mixedSpeed q F R S one one α) α ≐
      coeffAdd q F α (coeffScale q F (pred q) (coeffScalar q F R S δ)) :=
  (mul_pair_congr _ _ _ _ (mixed_speed_one_one _ _ _ _ _ hq hF hR hα) (.eqRefl _)).eqTrans
    (coeff_one_add_mul_alpha _ _ _ _ _ _ (le_trans Common.one_le_two hq) hα sq)

variable [ModularCoefficients]

theorem mixed_speed_delta_zero (q F R S δ α : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] mixedSpeed q F R S δ zero α ≐ coeffScalar q F R S δ := by
  have nil : Γ ⊢[PRAAx] coeffScalar q F R S zero ≐ coeffZero q F :=
    ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (rem_zero _)
  refine (sum_congr _ _ (.eqRefl _) ((mul_pair_congr _ _ _ _ nil (.eqRefl _)).eqTrans
    (empty_left_product _ _ _ _ _))).eqTrans ?_
  exact (add_comm_vec _ _ _ _).eqTrans (zero_scalar _ _ _ _ pos)

theorem mixed_speed_zero_zero (q F R S α : PTm n) (pos : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] mixedSpeed q F R S zero zero α ≐ coeffZero q F :=
  (mixed_speed_delta_zero _ _ _ _ _ _ pos).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (rem_zero _))

theorem mixed_speed_one_zero (q F R S α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] mixedSpeed q F R S one zero α ≐ coeffUnit q F R S :=
  (mixed_speed_delta_zero _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (coeff_unit_one _ _ _ _ hq hF hR)

theorem mixed_speed_zero_one (q F R S α : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hα : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α) :
    Γ ⊢[PRAAx] mixedSpeed q F R S zero one α ≐ α := by
  have pos := le_trans Common.one_le_two hq
  refine (mixed_speed_delta_one _ _ _ _ _ _ hq hF hR hα).eqTrans ?_
  refine (sum_congr _ _ (ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (rem_zero _)) hα.eqSymm).eqTrans ?_
  exact (zero_add_product _ _ _ _ _ _ pos).eqTrans hα

#print axioms mixed_speed_delta_one
#print axioms mixed_speed_alpha_add_delta
#print axioms mixed_speed_one_one
#print axioms coeff_one_add_mul_alpha
#print axioms mixed_speed_one_one_mul_alpha
#print axioms mixed_speed_delta_zero
#print axioms mixed_speed_zero_zero
#print axioms mixed_speed_one_zero
#print axioms mixed_speed_zero_one

end LeanProofs.IPRA.Algebra.FiniteSeries
