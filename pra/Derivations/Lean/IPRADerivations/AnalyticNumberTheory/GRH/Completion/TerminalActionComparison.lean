import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadActionTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalProjectorComparison

/-! The finite comparison from unscaled rational data. The action
and the two moment bounds are independent of the greedy history. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadGreedyScalar (translates)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (count)
open SpreadRestrictedTranslate (input)
open SpreadTranslatedArray (coordinates)
open SpreadTranslatedTable (reference)
open TerminalJoinNearBound (base farCutoff)
open TerminalLongFormBudget (rankFactor)
open TerminalProjectorComparison (Stack Norm data)

structure Action where
  entry : PTm 3
  perm : PTm 2
  inverse : PTm 2
  unitary : PTm 2
  lastGroup : PTm 1
  dimension : PTm 1
  blocks : PTm 1
  interior : PTm 1
  factors : PTm 1
  scale : PTm 1
  parameter : PTm 1

namespace Action

variable (a : Action)

def datum := input a.lastGroup a.dimension a.blocks a.interior a.factors a.parameter
def width := count a.blocks (succ a.interior) a.factors

def stack : Stack :=
  let X := coordinates a.entry
  let H := SpreadActionTests.scale a.entry a.dimension a.width a.datum a.scale
  ⟨X,a.entry,reference X,a.perm,a.inverse,a.lastGroup,a.dimension,a.blocks,a.interior,
    a.factors,H,a.parameter⟩

def tests (b : PTm 1) :=
  le one a.dimension ⋏ le one a.blocks ⋏ le one a.interior ⋏ le a.factors b ⋏
    le (pw b (num 9)) (succ a.interior) ⋏ le one a.scale ⋏
    SpreadActionTests.moments a.entry a.perm a.inverse a.unitary a.dimension a.width
      a.datum (accuracy b) a.scale

end Action

variable {Γ : List (Fm PTm 1)} (S : Inputs) (t M : PTm 1) (a : Action) (w : Norm)

theorem stack_checks (h : Γ ⊢[PRAAx] a.tests (base S cutoffCoordinate t)) :
    let s := a.stack
    Γ ⊢[PRAAx] SpreadProjectorOrbit.checks S cutoffCoordinate t M s.coordinates s.entry
      s.reference s.perm s.inverse s.lastGroup s.dimension s.blocks s.interior s.factors s.scale s.parameter := by
  intro s
  unfold Action.tests at h
  ipra_rcases h as ⟨hv,hc,hz,hf,level,hh,obs⟩
  let b := base S cutoffCoordinate t
  let r := count a.blocks a.interior a.factors
  let K := succ (translates S cutoffCoordinate t M a.dimension r)
  let E := rankFactor (farCutoff S cutoffCoordinate t) b
  have hd : Γ ⊢[PRAAx] le one a.width :=
    Common.one_le_mul _ _ hc (pw_one_le (Common.one_le_succ _) _)
  have paid := SpreadActionTests.estimates a.entry a.perm a.inverse a.unitary a.lastGroup
    a.dimension a.blocks a.interior a.factors a.parameter (accuracy b) a.scale K E hv hc hz hd hh obs
  exact .andI hv (.andI hc (.andI hf (.andI level paid)))

def checks (W : PTm 1) :=
  let z := data S t M a.stack w
  le one M ⋏ a.tests (base S cutoffCoordinate t) ⋏
    z.guards ⋏ z.nonzero ⋏ z.determinant ⋏ z.latticeTests W

theorem comparison (W : PTm 1) (h : Γ ⊢[PRAAx] checks S t M a w W) :
    Γ ⊢[PRAAx] TerminalProjectorComparison.checks S t M a.stack w W :=
  .andI h.andE₁ (.andI (stack_checks S t M a h.andE₂.andE₁) h.andE₂.andE₂)

#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison
