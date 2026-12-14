import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum
import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.SumDelta
import IPRADerivations.Algebra.FiniteSeries.PowerCutoff
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Evaluation of a Taylor series supported at one exponent

The exponent need not lie inside the truncation interval. If it
exceeds d, the order bound makes the corresponding power vanish.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem taylor_single_off (g : PTm 2) (q F R S N Z x i b H : PTm n)
    (row : Γ ⊢[PRAAx] inst2 g i x ≐ select (eqb i b) (coeffZero q F) H)
    (off : Γ ⊢[PRAAx] neg (i ≐ b)) :
    Γ ⊢[PRAAx] inst2 (taylorBody g) i (taylorData q F R S N Z x) ≐ jetZero q F N := by
  refine (taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (row.eqTrans (select_zero _ _ _ (eqb_of_ne off))) (.eqRefl _)).eqTrans
    (jet_act_coeff_zero _ _ _ _ _ _)

theorem taylor_single (g : PTm 2) (q F R S N d Z x a b H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d))
    (rows : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift d) ⟶
      inst2 g (var 0) (Syn.shift x) ≐ select (eqb (var 0) (Syn.shift b))
        (coeffZero (Syn.shift q) (Syn.shift F)) (Syn.shift H))) :
    Γ ⊢[PRAAx] taylorAt g q F R S N (succ d) Z x ≐
      jetAct q F R S N H (jetPower q F R S N Z b) := by
  have pos := le_trans Common.one_le_two hq
  unfold taylorAt
  ipra_specialize rows at b as row using [subst_inst2,subst_select,subst_eqb,subst_coeffZero]
  ipra_cases (lt_or_le b (succ d)) as [hit,miss] with [hq,hF,hR,low,cut,row,pos]
  · refine (jet_sum_delta _ _ _ _ _ _ _ pos hit ?_).eqTrans ?_
    · ipra_enter [hi,off] using [subst_taylorData]
      exact taylor_single_off _ _ _ _ _ _ _ _ _ _ _
        (rows.allOpen.wk.wk2.impE (Common.le_of_lt_succ hi)) (Order.ne_symm off)
    · have e := (row.impE (Common.le_of_lt_succ hit)).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))
      refine (jet_add_congr _ _ _ (.eqRefl _) (taylor_body_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
      exact (jet_zero_add_act _ _ _ _ _ _ _ pos).eqTrans (jet_act_congr _ _ _ _ _ e (.eqRefl _))
  · have nil := jet_power_out q F R S N Z a b hq hF hR low (le_trans cut (mul_le_mul_left a miss))
    refine Prf.eqTrans ?_ ((jet_act_congr _ _ _ _ _ (.eqRefl _) nil).eqTrans
      (jet_act_zero_series _ _ _ _ _ _ pos)).eqSymm
    refine (jet_sum_extend _ _ _ _ zero _ _ pos (zero_le _) ?_).eqTrans (jet_sum_zero _ _ _ _ _)
    ipra_enter [hi,_lo] with [miss] using [subst_taylorData]
    exact taylor_single_off _ _ _ _ _ _ _ _ _ _ _
      (rows.allOpen.wk.wk2.impE (Common.le_of_lt_succ hi)) (Common.ne_of_lt (lt_of_lt_of_le hi miss))

#print axioms taylor_single

end LeanProofs.IPRA.Algebra.FiniteSeries
