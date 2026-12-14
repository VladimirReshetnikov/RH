import IPRADerivations.Algebra.FiniteSeries.ShiftedSquare
import IPRADerivations.Algebra.FiniteSeries.MonomialScaleMap
import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic

/-! # Lifting even powers through the embedding X ↦ 1 + Y² -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem one_fixes_power (q F R S V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffPower q F R S V i) ≐ coeffPower q F R S V i := by
  have norm := coeff_power_unit q F R S V i hq hF hR
  exact (scalar_right_congr _ _ _ norm.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans norm)

variable [ModularCoefficients]

theorem map_shifted_minus_one (f : PTm 2) (q F R S J r s X Y x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hJ : Γ ⊢[PRAAx] le one J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (hx : Γ ⊢[PRAAx] inst2 f X x ≐ shiftedSquare q J r s Y) :
    Γ ⊢[PRAAx] inst2 f (coeffAdd q F X (coeffScale q F (pred q) (coeffUnit q F R S))) x ≐
      coeffPower q J r s Y two := by
  have pos := le_trans Common.one_le_two hq
  have map := coeff_map_scaled_power f q F R S q J r s x (pred q) X zero hq hF hR hq hJ hr hom
  have u := unit_square q J r s hq hJ hr
  have fixed := (scalar_right_congr q J one u.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans u)
  have norm := coeff_power_unit q J r s Y two hq hJ hr
  refine (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (sum_congr _ _ hx (b' := coeffScale q J (pred q) (coeffUnit q J r s)) ?_).eqTrans ?_
  · exact (congrInst2 f (scalar_right_congr _ _ _ (coeff_power_zero _ _ _ _ X).eqSymm) (.eqRefl _)).eqTrans
      (map.eqTrans (scalar_right_congr _ _ _ (coeff_power_zero _ _ _ _ _)))
  · refine (add_assoc_vec _ _ _ _ _ pos).eqTrans ?_
    refine (sum_congr _ _ (.eqRefl _) (coeff_add_inverse _ _ _ pos fixed)).eqTrans ?_
    refine (add_comm_vec _ _ _ _).eqTrans ?_
    exact (sum_congr _ _ (.eqRefl _) norm.eqSymm).eqTrans ((zero_add_product _ _ _ _ _ _ pos).eqTrans norm)

theorem map_shifted_even_power (f : PTm 2) (q F R S J r s X Y x i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hJ : Γ ⊢[PRAAx] le one J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (hx : Γ ⊢[PRAAx] inst2 f X x ≐ shiftedSquare q J r s Y) :
    Γ ⊢[PRAAx] inst2 f (coeffPower q F R S
      (coeffAdd q F X (coeffScale q F (pred q) (coeffUnit q F R S))) i) x ≐
      coeffPower q J r s Y (two*i) := by
  have base := map_shifted_minus_one f _ _ _ _ _ _ _ _ _ _ hq hF hR hJ hr hom hx
  exact (coeff_map_power f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    ((coeff_power_congr _ _ _ _ base (.eqRefl _)).eqTrans (coeff_power_mul _ _ _ _ _ _ _ hq hJ hr).eqSymm)

#print axioms one_fixes_power
#print axioms map_shifted_minus_one
#print axioms map_shifted_even_power

end LeanProofs.IPRA.Algebra.FiniteSeries
