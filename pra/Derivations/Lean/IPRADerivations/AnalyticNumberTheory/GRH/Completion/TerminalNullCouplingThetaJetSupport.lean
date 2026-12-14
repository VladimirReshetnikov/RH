import IPRADerivations.Algebra.FiniteSeries.SupportPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal

/-! The main exponential, correction and corrected prefactor preserve the allowed series positions. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_exponential_support (f : PTm 2) (x p k F R S X d N A m : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) (closed : Γ ⊢[PRAAx] supportClosed f x N)
    (hA : Γ ⊢[PRAAx] jetSupport f x (pw p k) F N A) :
    Γ ⊢[PRAAx] jetSupport f x (pw p k) F N (jetExponential p k F R S X d N A m) := by
  refine jet_support_sum _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hz,closed,hA] using
    [subst_inst2,subst_supportClosed,subst_jetSupport,subst_jetMainData,pw]
  ipra_rw [jet_main_at] using [subst_jetSupport]
  refine jet_support_scale _ _ _ _ _ _ _ ?_
  exact jet_support_act _ _ _ _ _ _ _ _ _ (jet_support_power _ _ _ _ _ _ _ _ _ hz closed hA)

theorem jet_correction_support (f : PTm 2) (x p k F R S X U C N E m : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) (closed : Γ ⊢[PRAAx] supportClosed f x N)
    (hE : Γ ⊢[PRAAx] jetSupport f x (pw p k) F N E) :
    Γ ⊢[PRAAx] jetSupport f x (pw p k) F N (jetCorrection p k F R S X U C N E m) := by
  refine jet_support_sum _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hz,closed,hE] using
    [subst_inst2,subst_supportClosed,subst_jetSupport,subst_jetResidualData,pw]
  ipra_rw [jet_residual_at] using [subst_jetSupport]
  exact jet_support_act _ _ _ _ _ _ _ _ _ (jet_support_power _ _ _ _ _ _ _ _ _ hz closed hE)

theorem jet_prefactor_support (f : PTm 2) (x p k F R S X U C N W E m : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) (closed : Γ ⊢[PRAAx] supportClosed f x N)
    (hW : Γ ⊢[PRAAx] jetSupport f x (pw p k) F N W)
    (hE : Γ ⊢[PRAAx] jetSupport f x (pw p k) F N E) :
    let q := pw p k
    Γ ⊢[PRAAx] jetSupport f x q F N
      (jetMul q F R S N W (jetCorrection p k F R S X U C N E m)) := by
  exact jet_support_mul _ _ _ _ _ _ _ _ _ closed hW
    (jet_correction_support f x p k F R S X U C N E m hz closed hE)

#print axioms jet_exponential_support
#print axioms jet_correction_support
#print axioms jet_prefactor_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
