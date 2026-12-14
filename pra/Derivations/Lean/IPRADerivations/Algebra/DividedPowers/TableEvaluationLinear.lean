import IPRADerivations.Algebra.DividedPowers.TableEvaluation
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.UnitSum

/-! # Additive and scalar laws for ordinary polynomials on a derivative table

The sum and coefficient action act row by row. Only the powers
of the argument use binomial multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_table_congr (q F R S d N : PTm n) {Z Z' A A' : PTm n}
    (hZ : Γ ⊢[PRAAx] Z ≐ Z') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] evalTable q F R S d N Z A ≐ evalTable q F R S d N Z' A' := by
  ipra_rw [hZ,hA] using [subst_evalTable]

theorem eval_table_zero (q F R S d N Z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] evalTable q F R S d N Z (jetZero q F (succ d)) ≐ jetZero q F N := by
  unfold evalTable tableTaylor
  refine (jet_sum_extend _ _ _ _ zero _ _ hq (zero_le _) ?_).eqTrans (jet_sum_zero _ _ _ _ _)
  ipra_enter [hi,_lo] using [subst_taylorData,subst_jetZero]
  refine (table_taylor_body _ _ _ _ _ _ _ _).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (jet_zero_at _ _ _ _ hi) (.eqRefl _)).eqTrans
    (jet_act_coeff_zero _ _ _ _ _ _)

theorem eval_table_add (q F R S d N Z A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let E := evalTable q F R S d N Z
    Γ ⊢[PRAAx] E (jetAdd q F (succ d) A B) ≐ jetAdd q F N (E A) (E B) := by
  refine jet_sum_add tableTaylorBody tableTaylorBody tableTaylorBody _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_taylorData,subst_jetAdd]
  refine (table_taylor_body _ _ _ _ _ _ _ _).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (jet_add_at _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (jet_act_coeff_add _ _ _ _ _ _ _ _ hq).eqTrans (jet_add_congr _ _ _
    (table_taylor_body _ _ _ _ _ _ _ _).eqSymm (table_taylor_body _ _ _ _ _ _ _ _).eqSymm)

theorem eval_table_act (q F R S d N Z C A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] evalTable q F R S d N Z (jetAct q F R S (succ d) C A) ≐
      jetAct q F R S N C (evalTable q F R S d N Z A) := by
  refine .eqSymm (jet_sum_act tableTaylorBody tableTaylorBody _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hq) ?_)
  ipra_enter [hi] with [hq,hF,hR] using [subst_taylorData,subst_jetAct,pw]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (table_taylor_body _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm (.eqRefl _)).eqTrans
    (table_taylor_body _ _ _ _ _ _ _ _).eqSymm

theorem eval_table_unit (q F R S d N Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] evalTable q F R S d N Z (jetUnit q F R S (succ d)) ≐ jetUnit q F R S N := by
  refine jet_sum_unit tableTaylorBody _ _ _ _ _ _ _ hq hF hR ?_ ?_
  · refine (table_taylor_body _ _ _ _ _ _ _ _).eqTrans ?_
    exact (jet_act_congr _ _ _ _ _ ((sequence_decode constantBody (i := zero) (Common.one_le_succ d)).eqTrans (constant_zero _ _ _))
      (table_power_zero _ _ _ _ _ _)).eqTrans (jet_act_unit_square _ _ _ _ _ hq hF hR)
  · ipra_enter [pos,hi] using [subst_taylorData,subst_jetUnit]
    refine (table_taylor_body _ _ _ _ _ _ _ _).eqTrans ?_
    refine (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)).eqTrans (jet_act_coeff_zero _ _ _ _ _ _)
    refine (sequence_decode constantBody hi).eqTrans ?_
    ipra_rw [Common.pos_of_one_le pos,constant_succ] using [subst_inst2]

#print axioms eval_table_congr
#print axioms eval_table_zero
#print axioms eval_table_add
#print axioms eval_table_act
#print axioms eval_table_unit

end LeanProofs.IPRA.Algebra.DividedPowers
