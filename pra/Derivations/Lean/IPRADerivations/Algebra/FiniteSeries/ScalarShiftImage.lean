import IPRADerivations.Algebra.FiniteSeries.ScalarShiftMap
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquareImage

/-! # Recovering the square in a translated extension

When X maps to Y² + δ, the difference X − δ maps to Y². Subtraction
uses the residue scalar q − 1 and requires a normalized summand. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_scalar_right (q F R S A δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (norm : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ A) :
    let B := coeffScalar q F R S δ
    Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F A B) (coeffScale q F (pred q) B) ≐ A := by
  have pos := le_trans Common.one_le_two hq
  have u := scalar_unit_fixed q F R S δ hq hF hR
  have fixed := (scalar_right_congr q F one u.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans u)
  refine (add_assoc_vec _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) (coeff_add_inverse _ _ _ pos fixed)).eqTrans ?_
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  exact (sum_congr _ _ (.eqRefl _) norm.eqSymm).eqTrans ((zero_add_product _ _ _ _ _ _ pos).eqTrans norm)

theorem map_translated_difference (f : PTm 2) (q F R S J r s X Y δ x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hJ : Γ ⊢[PRAAx] le one J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (hx : Γ ⊢[PRAAx] inst2 f X x ≐ translatedSquare q J r s Y δ) :
    Γ ⊢[PRAAx] inst2 f (coeffAdd q F X (coeffScale q F (pred q) (coeffScalar q F R S δ))) x ≐
      coeffPower q J r s Y two := by
  have pos := le_trans Common.one_le_two hq
  have map := coeff_map_scaled_power f q F R S q J r s x (pred q * δ) X zero hq hF hR hq hJ hr hom
  refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine Prf.eqTrans (sum_congr _ _ hx ?_)
    (cancel_scalar_right q J r s _ δ hq hJ hr (coeff_power_unit _ _ _ _ _ _ hq hJ hr))
  unfold coeffScalar
  refine (congrInst2 f (scale_mul _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos).eqSymm
  exact (congrInst2 f (scalar_right_congr _ _ _ (coeff_power_zero _ _ _ _ X).eqSymm) (.eqRefl _)).eqTrans
    (map.eqTrans (scalar_right_congr _ _ _ (coeff_power_zero _ _ _ _ _)))

#print axioms cancel_scalar_right
#print axioms map_translated_difference

end LeanProofs.IPRA.Algebra.FiniteSeries
