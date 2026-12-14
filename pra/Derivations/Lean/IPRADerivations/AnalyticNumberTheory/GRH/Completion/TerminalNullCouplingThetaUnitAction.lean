import IPRADerivations.Algebra.FiniteSeries.UnitAction
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! # The unit acts by reduction on packed monic series

Every Cauchy product is reduced, including an action by an arbitrary
constant coefficient. Neither input needs to be reduced beforehand. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_jet_mul_unit_as_scale_one (q F R S N A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetUnit q F R S N) ≐ jetScale q F N one A := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (jet_const_mul _ _ _ _ _ _ _ pos).eqTrans ?_
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetAct,subst_coeffUnit,subst_jetScale,pw]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (monic_unit_action _ _ _ _ _ hq hF hR).eqTrans (jet_scale_at _ _ _ _ _ _ hi).eqSymm

theorem monic_jet_mul_unit (q F R S N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetMul q F R S N A B) (jetUnit q F R S N) ≐
      jetMul q F R S N A B :=
  (monic_jet_mul_unit_as_scale_one _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_scale_one_product _ _ _ _ _ _ _ (le_trans Common.one_le_two hq))

theorem monic_jet_act_unit (q F R S N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N X A) (jetUnit q F R S N) ≐
      jetAct q F R S N X A := by
  have h := jet_const_mul q F R S N X A (le_trans Common.one_le_two hq)
  exact (jet_mul_congr _ _ _ _ _ h.eqSymm (.eqRefl _)).eqTrans
    ((monic_jet_mul_unit _ _ _ _ _ _ _ hq hF hR).eqTrans h)

#print axioms monic_jet_mul_unit_as_scale_one
#print axioms monic_jet_mul_unit
#print axioms monic_jet_act_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
