import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.Algebra.FiniteSeries.DiagonalWeights

/-! # Gap lists for the inert and ramified curves

Both lists have t+1 positive entries. The ramified list also
contains an initial zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable {n : ℕ}

inductive CurveBranch
  | inert
  | ramified

def CurveBranch.guard (s : CurveBranch) (p : PTm n) :=
  match s with
  | .inert => le two p
  | .ramified => rem p two ≐ one

def CurveBranch.gaps (s : CurveBranch) (t : PTm n) :=
  match s with
  | .inert => positiveGaps two (succ t)
  | .ramified => fullGaps (succ t)

def CurveBranch.count (s : CurveBranch) (t : PTm n) :=
  match s with
  | .inert => succ t
  | .ramified => succ (succ t)

def CurveBranch.step (s : CurveBranch) : PTm n :=
  match s with
  | .inert => two
  | .ramified => one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
