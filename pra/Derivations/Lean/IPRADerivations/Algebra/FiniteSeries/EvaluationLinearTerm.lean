import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum
import IPRADerivations.Algebra.FiniteSeries.JetDivisibility
import IPRADerivations.Algebra.FiniteSeries.JetEvaluation
import IPRADerivations.Algebra.FiniteSeries.Monomial
import IPRADerivations.Algebra.FiniteSeries.SumDelta

/-! # Evaluating a linear term on a divisible argument

A monomial within the truncation range can be evaluated at an arbitrary jet.
The first power includes multiplication by the unit. Keeping this factor
on the coefficient allows comparison of two linear terms on a divisible
argument without assuming either coefficient is reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_monomial_inside (q F R S d N Z i X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetMonomial q F (succ d) i X) ≐
      jetAct q F R S N X (jetPower q F R S N Z i) := by
  have hit := Common.lt_succ_of_le hi
  unfold evalJet taylorAt
  refine (jet_sum_delta _ _ _ _ _ _ _ hq hit ?_).eqTrans ?_
  · ipra_enter [hj,off] using [subst_taylorData,subst_jetMonomial]
    refine (taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)).eqTrans (jet_act_coeff_zero _ _ _ _ _ _)
    exact (jet_entry _ _).eqTrans (jet_monomial_miss _ _ _ _ _ _ hj off)
  · refine (jet_add_congr _ _ _ (.eqRefl _) (taylor_body_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
    refine (jet_zero_add_act _ _ _ _ _ _ _ hq).eqTrans (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _))
    exact (jet_entry _ _).eqTrans (jet_monomial_hit _ _ _ _ _ _ hit (.eqRefl _))

theorem eval_jet_linear_term_unit (q F R S d N Z X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetMonomial q F (succ d) one X) ≐
      jetAct q F R S N (coeffMul q F R S X (coeffUnit q F R S)) Z := by
  have pos := le_trans Common.one_le_two hq
  refine (eval_jet_monomial_inside _ _ _ _ _ _ _ _ _ pos hd).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) ?_).eqTrans (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR)
  refine (jet_power_succ _ _ _ _ _ _ zero).eqTrans ?_
  exact (jet_mul_congr _ _ _ _ _ (jet_power_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (jet_const_mul _ _ _ _ _ _ _ pos)

theorem eval_jet_linear_term (q F R S d N Z X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d)
    (fixedX : Γ ⊢[PRAAx] coeffMul q F R S X (coeffUnit q F R S) ≐ X) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetMonomial q F (succ d) one X) ≐
      jetAct q F R S N X Z :=
  (eval_jet_linear_term_unit _ _ _ _ _ _ _ _ hq hF hR hd).eqTrans
    (jet_act_congr _ _ _ _ _ fixedX (.eqRefl _))

theorem eval_jet_linear_term_congr (q F R S p d N Z X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (div : Γ ⊢[PRAAx] jetDivisible q F p N Z)
    (eq : Γ ⊢[PRAAx] coeffMul q F R S X (coeffScale q F p (coeffUnit q F R S)) ≐
      coeffMul q F R S Y (coeffScale q F p (coeffUnit q F R S))) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetMonomial q F (succ d) one X) ≐
      evalJet q F R S d N Z (jetMonomial q F (succ d) one Y) := by
  have pos := le_trans Common.one_le_two hq
  refine (eval_jet_linear_term_unit _ _ _ _ _ _ _ _ hq hF hR hd).eqTrans
    (Prf.eqTrans ?_ (eval_jet_linear_term_unit _ _ _ _ _ _ _ _ hq hF hR hd).eqSymm)
  refine jet_act_congr_of_scale _ _ _ _ _ _ _ _ _ pos hF div ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans
    (eq.eqTrans (coeff_scalar_right _ _ _ _ _ _ _ pos hF))

#print axioms eval_jet_monomial_inside
#print axioms eval_jet_linear_term_unit
#print axioms eval_jet_linear_term
#print axioms eval_jet_linear_term_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
