import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianMatrixFit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRefinement

/-! Use the right table itself as a reference frame. Only the
discrepancy of the conjugated left table has to be bounded. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : Data n) (r i J : PTm n)

def rightAt := tableAt a r a.original i

def discrepancy (R : PTm n) :=
  fits true (tableAt a r a.conjugate i) (rightAt a r i) (a.rows*a.classes) a.columns J R

theorem paired_fit {R S : PTm n} (hr : Γ ⊢[PRAAx] le one R) (h : Γ ⊢[PRAAx] le R S)
    (p : Γ ⊢[PRAAx] discrepancy a r i J S) :
    Γ ⊢[PRAAx] pairFits a r i (rightAt a r i) J R :=
  .andI (fit_weaken true hr h p) (fit_self _ _ _ _ _ hr)

#print axioms paired_fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
