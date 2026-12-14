import IPRADerivations.Algebra.DividedPowers.TableEvaluation
import IPRADerivations.Algebra.DividedPowers.TableOrder
import IPRADerivations.Algebra.FiniteSeries.OrderPower

/-! # Power laws and vanishing orders for divided-power tables -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_power_unit (q F R S N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] tableMul q F R S N (jetUnit q F R S N) (tablePower q F R S N A m) ≐
      tablePower q F R S N A m := by
  ipra_induct m using [subst_tableMul,subst_jetUnit,subst_tablePower]
  · ipra_rw [table_power_zero] using [subst_tableMul]
    have pos := le_trans Common.one_le_two hq
    exact (table_const_mul _ _ _ _ _ _ _ pos).eqTrans
      ((jet_const_mul _ _ _ _ _ _ _ pos).eqSymm.eqTrans (jet_unit_square _ _ _ _ _ hq hF hR))
  · ipra_step [ih] with [hq,hF,hR] using [subst_tableMul,subst_jetUnit,subst_tablePower]
    ipra_rw [table_power_succ] using [subst_tableMul]
    exact (table_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (table_mul_congr _ _ _ _ _ ih (.eqRefl _))

theorem table_power_add (q F R S N A i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] tablePower q F R S N A (i+j) ≐
      tableMul q F R S N (tablePower q F R S N A i) (tablePower q F R S N A j) := by
  ipra_induct j using [subst_tablePower,subst_tableMul]
  · ipra_rw [add_zero,table_power_zero] using [subst_tablePower,subst_tableMul]
    exact (table_power_unit _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (table_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
  · ipra_step [ih] with [hq,hF,hR] using [subst_tablePower,subst_tableMul]
    ipra_rw [add_succ,table_power_succ,table_power_succ,ih] using [subst_tablePower,subst_tableMul]
    exact table_mul_assoc _ _ _ _ _ _ _ _ hq hF hR

theorem table_vanish_power (q F R S N A a m : PTm n) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (tablePower q F R S N A m) (a*m) := by
  ipra_binduct m using [subst_jetVanish,subst_tablePower]
  · ipra_rw [mul_zero] using [subst_jetVanish]
    unfold jetVanish
    ipra_enter [_hi,hd]
    exact lt_zero_absurd _ hd
  · ipra_step [ih] with [hA] using [subst_jetVanish,subst_tablePower]
    ipra_rw [table_power_succ,mul_succ] using [subst_jetVanish]
    exact table_vanish_mul _ _ _ _ _ _ _ _ _ ih hA

theorem table_power_congr (q F R S N : PTm n) {A B i j : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] tablePower q F R S N A i ≐ tablePower q F R S N B j := by
  ipra_rw [h,e] using [subst_tablePower]

#print axioms table_power_unit
#print axioms table_power_add
#print axioms table_vanish_power
#print axioms table_power_congr

end LeanProofs.IPRA.Algebra.DividedPowers
