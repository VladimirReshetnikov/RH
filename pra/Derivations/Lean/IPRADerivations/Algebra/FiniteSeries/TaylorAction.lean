import IPRADerivations.Algebra.FiniteSeries.SumLinear
import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation

/-! # Coefficient actions on finite Taylor evaluations

Multiplying the argument by X multiplies the coefficient of order i by
X^i. Multiplying the value by X multiplies each coefficient by X.
The series length N and the number m of terms are independent. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_at_act (f g : PTm 2) (q F R S N m X B x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (inst2 f (var 0) (Syn.shift x))
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift X) (var 0)) ≐
      inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] taylorAt f q F R S N m (jetAct q F R S N X B) x ≐
      taylorAt g q F R S N m B y := by
  apply jet_sum_congr (taylorBody f) (taylorBody g)
  ipra_enter [hi] with [hq,hF,hR] using [subst_taylorData,subst_jetAct,pw]
  refine (taylor_body_at f _ _ _ _ _ _ _ _).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_act_power _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (rows.allOpen.wk.impE hi) (.eqRefl _)).eqTrans
    (taylor_body_at g _ _ _ _ _ _ _ _).eqSymm

theorem jet_act_taylor_at (f g : PTm 2) (q F R S N m X B x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift X) (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetAct q F R S N X (taylorAt f q F R S N m B x) ≐ taylorAt g q F R S N m B y := by
  refine jet_sum_act (taylorBody f) (taylorBody g) _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_taylorData,pw]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (taylor_body_at f _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (rows.allOpen.wk.impE hi) (.eqRefl _)).eqTrans
    (taylor_body_at g _ _ _ _ _ _ _ _).eqSymm

#print axioms taylor_at_act
#print axioms jet_act_taylor_at

end LeanProofs.IPRA.Algebra.FiniteSeries
