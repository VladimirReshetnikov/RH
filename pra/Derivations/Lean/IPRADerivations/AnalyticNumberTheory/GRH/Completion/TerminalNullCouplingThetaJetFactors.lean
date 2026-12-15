import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactors

/-! Encode the two families of finite series indexed by exponential order. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries (jetMainData subst_jetMainData jetMainBody jet_main_at)

def jetResidualData (p k F R S X U C N E : PTm n) :=
  pairT N (residualData p k F R S X U C E)
ipra_subst jetResidualData [subst_residualData]

def jetResidualBody : PTm 2 :=
  let v := fstT (sndT (var 1))
  let a := fstT (fstT v)
  let b := sndT (fstT v)
  let c := fstT (sndT v)
  let e := sndT (sndT v)
  jetResidualTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT e) (sndT e) (fstT (var 1)) (sndT (sndT (var 1))) (var 0)

theorem jet_residual_at (p k F R S X U C N E j : PTm n) :
    Γ ⊢[PRAAx] inst2 jetResidualBody j (jetResidualData p k F R S X U C N E) ≐
      jetResidualTerm p k F R S X U C N E j := by
  ipra_eval [jetResidualBody,jetResidualData,residualData,mainData,subst_jetResidualTerm]

#print axioms jet_residual_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
