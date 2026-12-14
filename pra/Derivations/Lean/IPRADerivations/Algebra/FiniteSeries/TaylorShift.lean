import IPRADerivations.Algebra.FiniteSeries.TaylorDilation
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum
import IPRADerivations.Algebra.FiniteSeries.CartesianSums
import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.Rectangle

/-! # Multiplication of a finite Taylor expansion by cZ

The coefficient recurrence computes the shifted prefix exactly. A bound
on the order of Z then allows the input and output cutoffs to coincide.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_shift_term (q F R S N Z X c i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N X (jetPower q F R S N Z i))
      (jetScale q F N c Z) ≐
        jetAct q F R S N (coeffScale q F c X) (jetPower q F R S N Z (succ i)) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_scaled _ _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqSymm
  exact jet_scale_congr _ _ _ (.eqRefl _) ((jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_power_succ _ _ _ _ _ _ _).eqSymm))

theorem taylor_shift_prefix (f g : PTm 2) (q F R S N d Z x y c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (start : Γ ⊢[PRAAx] inst2 g zero y ≐ coeffZero q F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      inst2 g (succ (var 0)) (Syn.shift y) ≐
        coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift c) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] jetMul q F R S N (taylorAt f q F R S N d Z x) (jetScale q F N c Z) ≐
      taylorAt g q F R S N (succ d) Z y := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct_upto d using [subst_taylorAt,subst_jetScale,subst_jetMul]
  · refine (jet_mul_congr _ _ _ _ _ (taylor_at_zero _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_zero_mul _ _ _ _ _ _).eqTrans (Prf.eqSymm ?_)
    refine (taylor_at_succ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (jet_add_congr _ _ _ (taylor_at_zero _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (jet_zero_add_act _ _ _ _ _ _ _ pos).eqTrans
      ((jet_act_congr _ _ _ _ _ start (.eqRefl _)).eqTrans (jet_act_coeff_zero _ _ _ _ _ _))
  · ipra_step [ih,hi] with [hq,hF,hR,pos] using [subst_taylorAt,subst_jetScale,subst_jetMul,pw]
    refine (jet_mul_congr _ _ _ _ _ (taylor_at_succ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_add_mul _ _ _ _ _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (taylor_at_succ _ _ _ _ _ _ _ _ _).eqSymm)
    exact jet_add_congr _ _ _ ih ((taylor_shift_term _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans
      (jet_act_congr _ _ _ _ _ (rows.allOpen.wk2.impE hi).eqSymm (.eqRefl _)))

theorem taylor_shift (f g : PTm 2) (q F R S N d Z x y a c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d))
    (start : Γ ⊢[PRAAx] inst2 g zero y ≐ coeffZero q F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      inst2 g (succ (var 0)) (Syn.shift y) ≐
        coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift c) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] jetMul q F R S N (taylorAt f q F R S N (succ d) Z x) (jetScale q F N c Z) ≐
      taylorAt g q F R S N (succ d) Z y := by
  have pos := le_trans Common.one_le_two hq
  refine Prf.eqTrans ?_ (taylor_shift_prefix _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR start rows)
  refine (jet_mul_congr _ _ _ _ _ (taylor_at_succ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (jet_add_mul _ _ _ _ _ _ _ _ pos).eqTrans ((jet_add_comm _ _ _ _ _).eqTrans ?_)
  refine (jet_add_congr _ _ _ ?_ (.eqRefl _)).eqTrans (jet_zero_add_mul _ _ _ _ _ _ _ pos)
  exact jet_vanish_zero_mul _ _ _ _ _ _ _ _ _
    (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ low))
    (jet_vanish_scale _ _ _ _ _ _ low) (le_congr (.eqRefl _) (mul_succ _ _) cut)

#print axioms taylor_shift_term
#print axioms taylor_shift_prefix
#print axioms taylor_shift

end LeanProofs.IPRA.Algebra.FiniteSeries
