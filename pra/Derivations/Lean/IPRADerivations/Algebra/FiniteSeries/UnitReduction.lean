import IPRADerivations.Algebra.FiniteSeries.UnitAction
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Foundations.SequenceEntries

/-! # The unit acts by reduction on finite series

Every Cauchy product is reduced, including an action by an arbitrary
constant coefficient. Neither input needs to be reduced beforehand. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

class UnitReduction [Coefficients] : Prop where
  unit_action {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A

variable [Coefficients] [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_mul_unit_as_scale_one (q F R S N A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ jetScale q F N one A := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (jet_const_mul _ _ _ _ _ _ _ pos).eqTrans ?_
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetAct,subst_coeffUnit,subst_jetScale,pw]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (UnitReduction.unit_action _ _ _ _ _ hq hF hR).eqTrans (jet_scale_at _ _ _ _ _ _ hi).eqSymm

theorem jet_product_unit_right (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N A B) (jetUnit q F R S N) ≐
      jetMul q F R S N A B :=
  (jet_mul_unit_as_scale_one _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_scale_one_product _ _ _ _ _ _ _ (le_trans Common.one_le_two hq))

theorem jet_action_unit_right (q F R S N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N X A) (jetUnit q F R S N) ≐
      jetAct q F R S N X A := by
  have h := jet_const_mul q F R S N X A (le_trans Common.one_le_two hq)
  exact (jet_mul_congr _ _ _ _ _ h.eqSymm (.eqRefl _)).eqTrans
    ((jet_product_unit_right _ _ _ _ _ _ _ hq hF hR).eqTrans h)

#print axioms jet_mul_unit_as_scale_one
#print axioms jet_product_unit_right
#print axioms jet_action_unit_right

end LeanProofs.IPRA.Algebra.FiniteSeries
