import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # Recover a period from an inverse character

An inverse of the j-th power with period m gives a period j*m
of the original coefficient. In degree two the two factors are
p+1 and p−1. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_inverse_period (q F R S Z V m j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hV : Γ ⊢[PRAAx] coeffPower q F R S V m ≐ coeffUnit q F R S)
    (pair : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S Z j) V ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffPower q F R S Z (j*m) ≐ coeffUnit q F R S := by
  refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (coeff_power_unit _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) hV.eqSymm).eqTrans ?_
  refine (coeff_power_product _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (coeff_power_congr _ _ _ _ pair (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR)

omit [Coefficients] in
theorem pred_square_factor (p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] pred (pw p two) ≐ succ p * pred p := by
  have pos := Common.pos_of_one_le hp
  have sq : Γ ⊢[PRAAx] pw p two ≐ succ (succ p * pred p) := by
    refine (Common.pw_two _).eqTrans ((congrMul pos pos).eqTrans ?_)
    refine Prf.eqTrans ?_ (congrSucc (congrMul (congrSucc pos) (.eqRefl _))).eqSymm
    ipra_ring
  exact (congrPred sq).eqTrans (pred_succ _)

theorem coeff_square_period (p q F R S Z V : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hV : Γ ⊢[PRAAx] coeffPower q F R S V (pred p) ≐ coeffUnit q F R S)
    (pair : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S Z (succ p)) V ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffPower q F R S Z (pred (pw p two)) ≐ coeffUnit q F R S := by
  refine (coeff_power_congr _ _ _ _ (.eqRefl _)
    (pred_square_factor p (le_trans Common.one_le_two hp))).eqTrans ?_
  exact coeff_inverse_period _ _ _ _ _ _ _ _ hq hF hR hV pair

#print axioms coeff_inverse_period
#print axioms pred_square_factor
#print axioms coeff_square_period

end LeanProofs.IPRA.Algebra.FiniteSeries
