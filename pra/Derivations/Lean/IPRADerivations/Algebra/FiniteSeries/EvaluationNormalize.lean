import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.Extend

/-! # Normalizing the outer series before evaluation

Adding zero to an arbitrary input may change its stored code.
Evaluation already returns a sum with reduced entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_zero_add_sum (f : PTm 2) (q F N t x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) (jetSum f q F N t x) ≐ jetSum f q F N t x :=
  (jet_add_comm _ _ _ _ _).eqTrans (jet_add_zero_sum _ _ _ _ _ _ hq)

theorem eval_jet_prepend_zero (q F R S d N Z A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (jetAdd q F (succ d) (jetZero q F (succ d)) A) ≐
      evalJet q F R S d N Z A := by
  refine (eval_jet_add _ _ _ _ _ _ _ _ _ hq).eqTrans ?_
  refine (jet_add_congr _ _ _ (eval_jet_zero _ _ _ _ _ _ _ hq) (.eqRefl _)).eqTrans ?_
  unfold evalJet taylorAt
  exact jet_zero_add_sum _ _ _ _ _ _ hq

#print axioms jet_zero_add_sum
#print axioms eval_jet_prepend_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
