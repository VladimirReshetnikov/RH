import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadOriginalMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalActionComparison

/-! Supply the action in the ordinary RH comparison from the
original representation. The retained translates, permutation
programs and loss scale are all computed. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison

open_ipra
open SpreadInducedRequest (original rows retained verify)
open SpreadInducedAction (index operator)
open SpreadRestrictedTranslate (input)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (count)

structure Full where
  entry : PTm 3
  perm : PTm 2
  inverse : PTm 2
  unitary : PTm 2
  lastGroup : PTm 1
  ambient : PTm 1
  dimension : PTm 1
  compression : PTm 1
  blocks : PTm 1
  interior : PTm 1
  factors : PTm 1
  parameter : PTm 1
  halfError : PTm 1
  discarded : PTm 1

namespace Full

variable {Γ : List (Fm PTm 1)} (a : Full)

def datum := input a.lastGroup a.ambient a.blocks a.interior a.factors a.parameter

def scale := a.halfError+a.halfError+a.discarded

def action : Action :=
  ⟨retained a.entry,index original a.perm,index original a.inverse,operator original rows a.unitary,
    a.lastGroup,a.dimension,a.blocks,a.interior,a.factors,a.scale,pairT a.compression a.datum⟩

def tests (b : PTm 1) :=
  le one a.dimension ⋏ le one a.blocks ⋏ le one a.interior ⋏ le a.factors b ⋏
    le (pw b (num 9)) (succ a.interior) ⋏
    SpreadInducedRequest.tests a.entry a.perm a.inverse a.unitary a.compression (succ a.lastGroup)
      a.dimension a.ambient (count a.blocks (succ a.interior) a.factors) a.datum
      (accuracy b) a.halfError a.discarded

theorem action_tests (b : PTm 1) (h : Γ ⊢[PRAAx] a.tests b) :
    Γ ⊢[PRAAx] a.action.tests b := by
  unfold tests at h
  ipra_rcases h as ⟨hv,hc,hz,hf,level,mom⟩
  have hh : Γ ⊢[PRAAx] le one a.halfError := mom.andE₁
  have hs : Γ ⊢[PRAAx] le one a.scale := by ipra_pos with [hh] using [scale]
  exact .andI hv (.andI hc (.andI hz (.andI hf (.andI level (.andI hs
    (verify a.entry a.perm a.inverse a.unitary a.compression a.lastGroup a.dimension
      a.ambient a.blocks a.interior a.factors a.parameter (accuracy b) a.halfError a.discarded hc mom))))))

#print axioms action_tests

end Full
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison
