import IPRADerivations.Algebra.FiniteSeries.Order
import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Orders of vanishing under powers and coefficientwise actions

If the first a coefficients vanish, the m-th power vanishes through
the first a*m positions that fit in the table. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_vanish_power (q F R S N A a m : PTm n) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (jetPower q F R S N A m) (a*m) := by
  ipra_binduct m using [subst_jetVanish,subst_jetPower]
  · ipra_rw [mul_zero] using [subst_jetVanish]
    unfold jetVanish
    ipra_enter [_hi,hd]
    exact lt_zero_absurd _ hd
  · ipra_step [ih] with [hA] using [subst_jetVanish,subst_jetPower]
    ipra_rw [jet_power_succ,mul_succ] using [subst_jetVanish]
    exact jet_vanish_mul _ _ _ _ _ _ _ _ _ ih hA

theorem jet_vanish_act (q F R S N X A a : PTm n) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (jetAct q F R S N X A) a := by
  unfold jetVanish
  ipra_enter [hi,hd] with [hA] using [subst_jetVanish,subst_jetAct]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_vanish_at _ _ _ _ _ _ hA hi hd)).eqTrans
    (empty_product _ _ _ _ _)

theorem jet_vanish_scale (q F N x A a : PTm n) (hA : Γ ⊢[PRAAx] jetVanish q F N A a) :
    Γ ⊢[PRAAx] jetVanish q F N (jetScale q F N x A) a := by
  unfold jetVanish
  ipra_enter [hi,hd] with [hA] using [subst_jetVanish,subst_jetScale]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_vanish_at _ _ _ _ _ _ hA hi hd)).eqTrans
    (scalar_zero_vec _ _ _)

#print axioms jet_vanish_power
#print axioms jet_vanish_act
#print axioms jet_vanish_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
