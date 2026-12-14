import IPRADerivations.Algebra.DividedPowers.TableEvaluationLinear
import IPRADerivations.Algebra.DividedPowers.TablePower
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm

/-! # Evaluating a monomial in the derivative convention

The first power acts by the coefficient unit. In the quotient
this gives exactly the class of the argument. -/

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

theorem eval_table_monomial (q F R S d N Z i X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] evalTable q F R S d N Z (jetMonomial q F (succ d) i X) ≐
      jetAct q F R S N X (tablePower q F R S N Z i) := by
  have hit := Common.lt_succ_of_le hi
  unfold evalTable tableTaylor
  refine (jet_sum_delta _ _ _ _ _ _ _ hq hit ?_).eqTrans ?_
  · ipra_enter [hj,off] using [subst_taylorData,subst_jetMonomial]
    refine (table_taylor_body _ _ _ _ _ _ _ _).eqTrans ?_
    exact (jet_act_congr _ _ _ _ _ (jet_monomial_miss _ _ _ _ _ _ hj off) (.eqRefl _)).eqTrans
      (jet_act_coeff_zero _ _ _ _ _ _)
  · refine (jet_add_congr _ _ _ (.eqRefl _) (table_taylor_body _ _ _ _ _ _ _ _)).eqTrans ?_
    refine (jet_zero_add_act _ _ _ _ _ _ _ hq).eqTrans ?_
    exact jet_act_congr _ _ _ _ _ (jet_monomial_hit _ _ _ _ _ _ hit (.eqRefl _)) (.eqRefl _)

theorem eval_table_linear_term (q F R S d N Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) :
    let u := coeffUnit q F R S
    Γ ⊢[PRAAx] evalTable q F R S d N Z (jetMonomial q F (succ d) one u) ≐
      jetAct q F R S N u Z := by
  have pos := le_trans Common.one_le_two hq
  refine (eval_table_monomial _ _ _ _ _ _ _ _ _ pos hd).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) ?_).eqTrans
    ((jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans
      (jet_act_congr _ _ _ _ _ (unit_square _ _ _ _ hq hF hR) (.eqRefl _)))
  refine (table_power_succ _ _ _ _ _ _ zero).eqTrans ?_
  exact (table_mul_congr _ _ _ _ _ (table_power_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (table_const_mul _ _ _ _ _ _ _ pos)

#print axioms eval_table_monomial
#print axioms eval_table_linear_term

end LeanProofs.IPRA.Algebra.DividedPowers
