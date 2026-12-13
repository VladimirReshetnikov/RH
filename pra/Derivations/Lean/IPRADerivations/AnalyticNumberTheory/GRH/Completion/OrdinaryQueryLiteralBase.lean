import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselCofinal

/-! Supply the literal packet precision from ordinary domination. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)

variable {Γ : List (Fm PTm 1)}

theorem dominates.literal_base {M : PRAModel} {x : M.V} (dom : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    le (num 9) (TerminalJoinNearBound.base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder))
      ∈ theory M x := by
  intro r
  have use := prepend (dom.ordinary_supply y) (by simp [Uses] : Uses (theory M x) [])
  have src := r.supply_sources r.tailOrder
  exact close (maximal M x) use
    (SpreadBesselCofinal.base _ _ _ src.andE₁ src.andE₂ (r.supply_large r.tailOrder)).andE₁

#print axioms dominates.literal_base

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
