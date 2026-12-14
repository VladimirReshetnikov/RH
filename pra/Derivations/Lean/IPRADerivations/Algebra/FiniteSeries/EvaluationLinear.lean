import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Algebra.FiniteSeries.TaylorAdd
import IPRADerivations.Algebra.FiniteSeries.TaylorAction
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram

/-! # Linearity of evaluation at a finite jet

Each identity holds for every argument Z, independently of its
order of vanishing and of the output length.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_zero (q F R S d N Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetZero q F (succ d)) ≐ jetZero q F N := by
  unfold evalJet taylorAt
  refine (jet_sum_extend _ _ _ _ zero _ _ hq (zero_le _) ?_).eqTrans (jet_sum_zero _ _ _ _ _)
  ipra_enter [hi,_lo] using [subst_taylorData,subst_jetZero]
  refine (taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ ((jet_entry _ _).eqTrans (jet_zero_at _ _ _ _ hi)) (.eqRefl _)).eqTrans
    (jet_act_coeff_zero _ _ _ _ _ _)

theorem eval_jet_add (q F R S d N Z A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let E := evalJet q F R S d N Z
    Γ ⊢[PRAAx] E (jetAdd q F (succ d) A B) ≐ jetAdd q F N (E A) (E B) := by
  refine .eqSymm (taylor_at_add _ _ _ _ _ _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] using [subst_jetAdd]
  refine (jet_entry _ _).eqTrans ((jet_add_at _ _ _ _ _ _ hi).eqTrans ?_)
  exact sum_congr _ _ (jet_entry _ _).eqSymm (jet_entry _ _).eqSymm

theorem eval_jet_scale (q F R S d N Z c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetScale q F (succ d) c A) ≐
      jetScale q F N c (evalJet q F R S d N Z A) := by
  unfold evalJet taylorAt
  refine .eqSymm (jet_sum_scale _ _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq] using [subst_taylorData,subst_jetScale]
  refine (jet_scale_congr _ _ _ (.eqRefl _) (taylor_body_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_act_scaled_coeff _ _ _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (taylor_body_at _ _ _ _ _ _ _ _ _).eqSymm
  refine jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)
  exact (scalar_right_congr _ _ _ (jet_entry _ _)).eqTrans
    ((jet_entry _ _).eqTrans (jet_scale_at _ _ _ _ _ _ hi)).eqSymm

theorem eval_jet_act (q F R S d N Z C A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetAct q F R S (succ d) C A) ≐
      jetAct q F R S N C (evalJet q F R S d N Z A) := by
  refine .eqSymm (jet_act_taylor_at _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_)
  ipra_enter [hi] using [subst_jetAct]
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_entry _ _)).eqTrans
    ((jet_entry _ _).eqTrans (jet_act_at _ _ _ _ _ _ _ _ hi)).eqSymm

theorem eval_jet_sum (f g : PTm 2) (q F R S d N Z m x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      evalJet (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift d)
        (Syn.shift N) (Syn.shift Z) (inst2 f (var 0) (Syn.shift x)) ≐
          inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetSum f q F (succ d) m x) ≐ jetSum g q F N m y := by
  ipra_induct_upto m using [subst_evalJet,subst_jetSum]
  · refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (jet_sum_zero _ _ _ _ _)).eqTrans ?_
    exact (eval_jet_zero _ _ _ _ _ _ _ hq).eqTrans (jet_sum_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_evalJet,subst_jetSum]
    refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (jet_sum_succ _ _ _ _ _ _)).eqTrans ?_
    refine (eval_jet_add _ _ _ _ _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (jet_sum_succ _ _ _ _ _ _).eqSymm)
    exact jet_add_congr _ _ _ ih (rows.allOpen.wk2.impE hi)

#print axioms eval_jet_zero
#print axioms eval_jet_add
#print axioms eval_jet_scale
#print axioms eval_jet_act
#print axioms eval_jet_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
