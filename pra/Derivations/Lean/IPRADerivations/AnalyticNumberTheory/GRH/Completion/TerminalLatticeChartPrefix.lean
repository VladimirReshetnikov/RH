import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartRecurrence

/-! An extension of the original 2m traces has exactly the same
Hankel matrix, right hand side and recovered coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open TerminalTraceRecovery (modulus)

export LeanProofs.IPRA.Analysis.IntegerHankel
  (extendsTrace subst_extendsTrace extend_at same_hankel same_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_modulus (T U m : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] modulus T m ≐ modulus U m := by
  unfold modulus TerminalTraceRecovery.recover
  ipra_congr (TerminalInverseColumn.read (TerminalLocalSolver.solve (var 0) (var 1) (var 2)) (var 2) : PTm 3)
    with [same_hankel _ _ _ h,same_tail _ _ _ h,.eqRefl m]

#print axioms same_modulus

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
