import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySupply

/-! Select the exceptional prime on the actual input. Its interval, the progression certificate and both size inequalities follow just from domination. Field-specific divisibility remains a separate problem. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open NearRowsCofinal (cutoffCoordinate)
open SignedGammaWindowSelection.Grid (scalarAt)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateSelected (certified)
open TerminalRateLevel (normalize)
open TerminalRateSchedule (window)
open RHEndpointUnit (cutoff)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {A B : PTm 1}

def exceptional (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t D : PTm 1) :=
  level s cutoffCoordinate t (normalize s cutoffCoordinate D)

theorem level_of_supply (r : Request) (t B D : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard t] ⊢[PRAAx]
      certified r.movingInputs cutoffCoordinate (movingOrder t) B
        (normalize r.movingInputs cutoffCoordinate D) := by
  have src := r.supply_sources t
  exact TerminalRateLevel.choose _ _ _ _ _ src.andE₁ src.andE₂ Prf.hyp0.andE₂.andE₂
    (selected_query r hN).andE₂.andE₁.wk Prf.hyp0.andE₂.andE₁

theorem dominates.level (h : dominates M x) (y B D : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    certified r.movingInputs cutoffCoordinate (movingOrder r.tailOrder) B
      (normalize r.movingInputs cutoffCoordinate D) ∈ theory M x := by
  intro r
  exact close (maximal M x) (prepend (h.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
    (level_of_supply r r.tailOrder B D (le_add_left _ _))

theorem dominates.window (h : dominates M x) (y B D : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let t := movingOrder r.tailOrder
    TerminalRateSchedule.window (data s cutoffCoordinate t B (exceptional s t D)) ∈ theory M x :=
  (And.right (And.right (And.right (h.level y B D))))

#print axioms level_of_supply
#print axioms dominates.level
#print axioms dominates.window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
