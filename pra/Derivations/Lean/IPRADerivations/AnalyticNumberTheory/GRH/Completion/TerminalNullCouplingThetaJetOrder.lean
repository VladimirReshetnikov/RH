import IPRADerivations.Algebra.FiniteSeries.ExponentialOrder
import IPRADerivations.Algebra.FiniteSeries.GradedProduct
import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetFactors

/-! The i-th exponential term starts in degree at least a*i if the exponent starts in degree a. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

export LeanProofs.IPRA.Algebra.FiniteSeries (orderExpBody order_exp_at orderExp subst_orderExp
  order_exp_graded jet_main_initial jet_main_zero_arg order_exp_zero)

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_main_graded (p k F R S X d N A a m : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a) :
    Γ ⊢[PRAAx] gradedThrough jetMainBody (pw p k) F N (jetMainData p k F R S X d N A) a m := by
  unfold gradedThrough
  ipra_enter [_hi] with [hA] using [subst_jetVanish,subst_jetMainData,pw]
  ipra_rw [jet_main_at] using [subst_jetVanish]
  exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hA))

theorem jet_residual_graded (p k F R S X U C N E a m : PTm n)
    (hE : Γ ⊢[PRAAx] jetVanish (pw p k) F N E a) :
    Γ ⊢[PRAAx] gradedThrough jetResidualBody (pw p k) F N
      (jetResidualData p k F R S X U C N E) a m := by
  unfold gradedThrough
  ipra_enter [_hi] with [hE] using [subst_jetVanish,subst_jetResidualData,pw]
  ipra_rw [jet_residual_at] using [subst_jetVanish]
  exact jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hE)

#print axioms jet_main_graded
#print axioms jet_residual_graded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
