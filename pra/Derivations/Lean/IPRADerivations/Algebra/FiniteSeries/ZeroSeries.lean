import IPRADerivations.Algebra.FiniteSeries.SupportPower
import IPRADerivations.Algebra.FiniteSeries.Order
import IPRADerivations.Foundations.SequenceEntries

/-! # Zero series and the multiplicative unit -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_support_zero (f : PTm 2) (x q F N : PTm n) :
    Γ ⊢[PRAAx] jetSupport f x q F N (jetZero q F N) := by
  unfold jetSupport
  ipra_enter [hi,_out] using [subst_jetZero,subst_inst2]
  exact jet_zero_at _ _ _ _ hi

theorem jet_vanish_zero (q F N a : PTm n) :
    Γ ⊢[PRAAx] jetVanish q F N (jetZero q F N) a := by
  unfold jetVanish
  ipra_enter [hi,_low] using [subst_jetZero]
  exact jet_zero_at _ _ _ _ hi

theorem jet_scale_zero_series (q F N a : PTm n) :
    Γ ⊢[PRAAx] jetScale q F N a (jetZero q F N) ≐ jetZero q F N := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetScale,subst_jetZero]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_zero_at _ _ _ _ hi)).eqTrans ?_
  exact (scalar_zero_vec _ _ _).eqTrans (jet_zero_at _ _ _ _ hi).eqSymm

theorem jet_act_zero_series (q F R S N X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetAct q F R S N X (jetZero q F N) ≐ jetZero q F N :=
  (jet_const_mul _ _ _ _ _ _ _ hq).eqSymm.eqTrans (jet_mul_zero _ _ _ _ _ _)

theorem jet_zero_add_unit (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) (jetUnit q F R S N) ≐ jetUnit q F R S N := by
  have sq := jet_unit_square q F R S N hq hF hR
  refine (jet_add_congr _ _ _ (.eqRefl _) sq.eqSymm).eqTrans ?_
  exact (jet_zero_add_mul _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans sq

theorem jet_act_unit_square (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) (jetUnit q F R S N) ≐ jetUnit q F R S N :=
  (jet_const_mul _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans
    (jet_unit_square _ _ _ _ _ hq hF hR)

#print axioms jet_support_zero
#print axioms jet_vanish_zero
#print axioms jet_scale_zero_series
#print axioms jet_act_zero_series
#print axioms jet_zero_add_unit
#print axioms jet_act_unit_square

end LeanProofs.IPRA.Algebra.FiniteSeries
