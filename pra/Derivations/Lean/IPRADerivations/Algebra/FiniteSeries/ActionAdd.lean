import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Additivity of the coefficient action on finite series

Writing the action as multiplication by a constant series lets us use
the product identities even when an input table is not reduced. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_add (q F R S N X A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N X (jetAdd q F N A B) ≐
      jetAdd q F N (jetAct q F R S N X A) (jetAct q F R S N X B) :=
  (jet_const_mul _ _ _ _ _ _ _ hq).eqSymm.eqTrans
    ((jet_mul_add _ _ _ _ _ _ _ _ hq).eqTrans (jet_add_congr _ _ _
      (jet_const_mul _ _ _ _ _ _ _ hq) (jet_const_mul _ _ _ _ _ _ _ hq)))

theorem jet_act_scale (q F R S N X a A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetAct q F R S N X (jetScale q F N a A) ≐
      jetScale q F N a (jetAct q F R S N X A) := by
  refine (jet_const_mul _ _ _ _ _ _ _ hq).eqSymm.eqTrans ((jet_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans ?_)
  exact (jet_scale_mul _ _ _ _ _ _ _ _ hq).eqTrans (jet_scale_congr _ _ _ (.eqRefl _)
    ((jet_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans (jet_const_mul _ _ _ _ _ _ _ hq)))

theorem jet_zero_add_act (q F R S N X A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) (jetAct q F R S N X A) ≐ jetAct q F R S N X A := by
  ipra_rw [(jet_const_mul q F R S N X A hq).eqSymm] using [subst_jetAdd]
  exact jet_zero_add_mul _ _ _ _ _ _ _ hq

#print axioms jet_act_add
#print axioms jet_act_scale
#print axioms jet_zero_add_act

end LeanProofs.IPRA.Algebra.FiniteSeries
