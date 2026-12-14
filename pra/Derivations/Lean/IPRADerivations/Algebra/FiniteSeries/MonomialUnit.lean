import IPRADerivations.Algebra.FiniteSeries.MonomialProduct

/-! # Coefficient actions on monomials at any truncation length -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_monomial (q F R S N C i V : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N C (jetMonomial q F N i V) ≐
      jetMonomial q F N i (coeffMul q F R S C V) := by
  refine (jet_const_mul _ _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (jet_monomial_const _ _ _ _).eqSymm (.eqRefl _)).eqTrans ?_
  exact (jet_monomial_mul _ _ _ _ _ _ _ _ _ hq).eqTrans
    (jet_monomial_congr _ _ _ (zero_add _) (.eqRefl _))

theorem jet_act_unit_monomial (q F R S N i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) (jetMonomial q F N i (coeffUnit q F R S)) ≐
      jetMonomial q F N i (coeffUnit q F R S) :=
  (jet_act_monomial _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (jet_monomial_congr _ _ _ (.eqRefl _) (unit_square _ _ _ _ hq hF hR))

#print axioms jet_act_monomial
#print axioms jet_act_unit_monomial

end LeanProofs.IPRA.Algebra.FiniteSeries
