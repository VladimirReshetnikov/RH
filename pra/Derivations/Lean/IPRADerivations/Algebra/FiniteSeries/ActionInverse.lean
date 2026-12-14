import IPRADerivations.Algebra.FiniteSeries.CoefficientPeriodic
import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Foundations.SequenceEntries

/-! # Additive inverses of coefficient actions

Every coefficient of an action is a product, so scaling by one
fixes it even for arbitrary input codes. In modular coefficients
this gives an additive inverse by scaling by q − 1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_empty (q F R S N X : PTm n) :
    Γ ⊢[PRAAx] jetAct q F R S N X (jetZero q F N) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetAct,subst_jetZero]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_zero_at _ _ _ _ hi)).eqTrans ?_
  exact (empty_product _ _ _ _ _).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm

theorem jet_one_act (q F R S N X A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetScale q F N one (jetAct q F R S N X A) ≐ jetAct q F R S N X A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetScale,subst_jetAct]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  exact (one_product _ _ _ _ _ _ hq).eqTrans (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm

variable [ModularCoefficients]

theorem jet_neg_add_act (q F R S N X A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let Y := jetAct q F R S N X A
    Γ ⊢[PRAAx] jetAdd q F N (jetScale q F N (pred q) Y) Y ≐ jetZero q F N := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetAdd,subst_jetScale,subst_jetAct,subst_jetZero]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_zero_at _ _ _ _ hi).eqSymm)
  refine (sum_congr _ _ ((jet_scale_at _ _ _ _ _ _ hi).eqTrans
    (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi))) (jet_act_at _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  exact (add_comm_vec _ _ _ _).eqTrans (coeff_add_inverse _ _ _ hq (one_product _ _ _ _ _ _ hq))

#print axioms jet_act_empty
#print axioms jet_one_act
#print axioms jet_neg_add_act

end LeanProofs.IPRA.Algebra.FiniteSeries
