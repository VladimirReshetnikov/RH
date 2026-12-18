import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonPrefix
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SignedRuns

/-! Constant runs of sorted valuations on the Newton path use
the general signed-sequence bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonRun

open_ipra

export LeanProofs.IPRA.Analysis.SignedRuns
  (flat running reached step subst_flat subst_running subst_reached subst_step finish)

theorem subst_up {n k : ℕ} (σ : Fin n → PTm k) (A : ZT n) :
    (InductTactics.ztShift A).subst (Syn.up σ) = InductTactics.ztShift (A.subst σ) :=
  InductTactics.ztShift_subst_up σ A

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonRun
