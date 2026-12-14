import IPRADerivations.Algebra.FiniteSeries.EvaluationLeading
import IPRADerivations.Algebra.FiniteSeries.EvaluationMonomial
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit
import IPRADerivations.Algebra.FiniteSeries.EvaluationNormalize
import IPRADerivations.Algebra.FiniteSeries.TwoTerms

/-! # Removing the constant term after substitution -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_constant (q F R S d Y C : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one) :
    Γ ⊢[PRAAx] entry (evalJet q F R S d (succ d) Y C) zero ≐
      coeffMul q F R S (entry C zero) (coeffUnit q F R S) := by
  have any : Γ ⊢[PRAAx] jetVanish q F (succ d) C zero := by
    unfold jetVanish
    ipra_enter [_hi,hz]
    exact lt_zero_absurd _ hz
  refine (eval_jet_leading_power _ _ _ _ _ _ _ _ _ hq low any (zero_le d) (Common.one_le_succ d)).eqTrans ?_
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_power_zero _ _ _ _ _)

theorem eval_jet_remove_constant (q F R S d Y C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (zeroC : Γ ⊢[PRAAx] entry (evalJet q F R S d (succ d) Y C) zero ≐ coeffZero q F) :
    let N := succ d
    let M := jetMonomial q F N
    Γ ⊢[PRAAx] evalJet q F R S d N Y C ≐
      evalJet q F R S d N Y (jetAdd q F N (M one (entry C one)) (cutBelow q F N C two)) := by
  intro N M
  have pos := le_trans Common.one_le_two hq
  have top := (eval_jet_constant _ _ _ _ _ _ _ pos low).eqSymm.eqTrans zeroC
  have constant : Γ ⊢[PRAAx] evalJet q F R S d N Y (M zero (entry C zero)) ≐ jetZero q F N := by
    refine (eval_jet_monomial _ _ _ _ _ _ _ _ _ _ hq hF hR low
      (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))).eqTrans ?_
    have mon := (jet_power_zero q F R S N Y (Γ := Γ)).eqTrans (jet_monomial_const _ _ _ _).eqSymm
    refine (jet_act_congr _ _ _ _ _ (.eqRefl _) mon).eqTrans ((jet_act_monomial _ _ _ _ _ _ _ _ pos).eqTrans ?_)
    exact (jet_monomial_congr _ _ _ (.eqRefl _) top).eqTrans (jet_monomial_zero _ _ _ _)
  have split : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) C ≐
      jetAdd q F N (jetAdd q F N (M one (entry C one)) (cutBelow q F N C two)) (M zero (entry C zero)) := by
    refine jet_two_terms _ _ _ _ _ _ _ _ _ pos (le_refl _) (le_refl _) (.impI (.eqRefl _)) (.impI (.eqRefl _)) ?_
    ipra_enter [_hi,early,hz,ho]
    ipra_cases (zero_or_succ (var 0)) as [z,s] with [hz,ho,early]
    · exact .botE _ (hz.impE z.eqSymm)
    · exact .botE _ (ho.impE (le_antisymm (Common.one_le_of_pos s) (Common.le_of_lt_succ early)))
  refine (eval_jet_prepend_zero _ _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) split).eqTrans ?_
  refine (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (jet_add_congr _ _ _ (.eqRefl _) constant).eqTrans ?_
  unfold evalJet taylorAt
  exact jet_add_zero_sum _ _ _ _ _ _ pos

#print axioms eval_jet_constant
#print axioms eval_jet_remove_constant

end LeanProofs.IPRA.Algebra.FiniteSeries
