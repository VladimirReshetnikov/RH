import IPRADerivations.Algebra.FiniteSeries.FilteredDilation
import IPRADerivations.Algebra.FiniteSeries.ShiftRescaleSplit

/-! # Recover ordinary rescaling from a shifted dilation

Restoring the removed factor by the action of X itself is valid
because the shifted rescaling is fixed by the unit. This also
works for unreduced coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_dilation_vanish (q F N p A a : PTm n) (low : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (jetDilation q F N p A) a := by
  unfold jetVanish
  ipra_enter [hi,early] with [low] using [subst_jetVanish,subst_jetDilation]
  refine (jet_dilation_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_vanish_at _ _ _ _ _ _ low hi early)).eqTrans
    (scalar_zero_vec _ _ _)

theorem jet_act_power_one_of_fixed (q F R S N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) A ≐ A) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffPower q F R S X one) A ≐ jetAct q F R S N X A := by
  refine (jet_act_congr _ _ _ _ _ (coeff_power_succ _ _ _ _ _ zero) (.eqRefl _)).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _)
    (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
    (.eqRefl _)).eqTrans ?_
  exact (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (jet_act_congr _ _ _ _ _ (.eqRefl _) fixed)

theorem jet_act_of_shift_dilation (q F R S N X p T W : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N T one)
    (dil : Γ ⊢[PRAAx] shiftRescale q F R S N X T ≐ jetDilation q F N p W) :
    Γ ⊢[PRAAx] jetAct q F R S N X (jetDilation q F N p W) ≐ jetRescale q F R S N X T := by
  have fix := (offset_rescale_unit_action q F R S N X one T hq hF hR).eqTrans dil
  have fixed := (jet_act_congr _ _ _ _ _ (.eqRefl _) dil.eqSymm).eqTrans fix
  refine (jet_act_power_one_of_fixed _ _ _ _ _ _ _ hq hF hR fixed).eqSymm.eqTrans ?_
  refine (jet_dilation_act _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqSymm.eqTrans ?_
  exact jet_dilation_of_shift_rescale _ _ _ _ _ _ _ _ _ hq hF hR low dil

#print axioms jet_dilation_vanish
#print axioms jet_act_power_one_of_fixed
#print axioms jet_act_of_shift_dilation

end LeanProofs.IPRA.Algebra.FiniteSeries
