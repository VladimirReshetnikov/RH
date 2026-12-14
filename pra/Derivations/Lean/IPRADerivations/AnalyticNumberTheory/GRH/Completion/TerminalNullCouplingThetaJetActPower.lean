import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetAct

/-! Separate the power of a constant coefficient from the power of a finite series. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem jet_act_mul_right (q F R S N A X B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetAct q F R S N X B) ≐
      jetAct q F R S N X (jetMul q F R S N A B) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ((jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ _ pos hF)

theorem jet_act_power (q F R S N X A j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetAct q F R S N X A) j ≐
      jetAct q F R S N (monicPower q F R S X j) (jetPower q F R S N A j) := by
  ipra_induct j using [subst_jetPower,subst_jetAct,subst_monicPower]
  · refine (jet_power_zero _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
      (jet_act_congr _ _ _ _ _ (monic_power_zero _ _ _ _ _) (jet_power_zero _ _ _ _ _ _)).eqSymm)
    exact (jet_unit_square q F R S N hq hF hR).eqSymm.eqTrans
      (jet_const_mul q F R S N _ _ (le_trans Common.one_le_two hq))
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower,subst_jetAct,subst_monicPower,pw]
    refine (jet_power_succ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
      (jet_act_congr _ _ _ _ _ (monic_power_succ _ _ _ _ _ _) (jet_power_succ _ _ _ _ _ _ _)).eqSymm)
    refine (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans
      ((jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
    exact (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_act_mul_right _ _ _ _ _ _ _ _ hq hF hR)).eqTrans
      (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR)

#print axioms jet_act_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
