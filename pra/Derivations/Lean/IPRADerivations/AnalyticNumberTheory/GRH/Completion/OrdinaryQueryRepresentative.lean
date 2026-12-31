import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingProjectedLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMovingTranslation

/-! # The representative comparison at the input to the rank covers

The first coordinate of a joint input selects the arithmetic data.
The points and both shell addresses may also use the other coordinate.
The same statement holds with any projection in place of the first. -/

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 69000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation pull pull_bounds)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (generatorAt movingPoint pointComparison
  principalNorm projected_comparison)
open TerminalLiftLevel (generator)

def queryComparison (r : Request) (h x : PTm 1) (F G f g : PTm 2)
    (U V D t R u y s i v j q p : PTm 1) :=
  let w := r.movingInputs
  let a := movingOrder h
  pointComparison F G f g (inst1 w.twist x) (inst1 cutoffCoordinate x) U V D t R u
    (inst1 (principalNorm w cutoffCoordinate a) x) y s i v j q p
    (generatorAt (generator w cutoffCoordinate a) x)

variable {F G : PTm 2} {U V D t R u : PTm 1}

theorem comparison_of_supply (r : Request) (h x : PTm 1) (f g : PTm 2) (y s i v j q p : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let d := inst1 r.movingInputs.twist x
    let X := inst1 cutoffCoordinate x
    [movingPoint G d X V R u, movingPoint F d X U D t, (r.supplyGuard h).subst ![x]]
      ⊢[PRAAx] queryComparison r h x F G f g U V D t R u y s i v j q p := by
  intro d X
  have res := query_twist_residue r hN
  have level := trace_level_of_supply r h hN
  exact projected_comparison x f g y s i v j q p res level

theorem dominatesAt.point_comparison {M : PRAModel} {z : M.V} {x : PTm 1}
    (hi : dominatesAt M z x) (f g : PTm 2) (y s i v j q p : PTm 1)
    (target : movingPoint F (inst1 rankRequest.movingInputs.twist x) (inst1 cutoffCoordinate x)
      U D t ∈ theory M z)
    (source : movingPoint G (inst1 rankRequest.movingInputs.twist x) (inst1 cutoffCoordinate x)
      V R u ∈ theory M z) :
    queryComparison rankRequest rankRequest.tailOrder x F G f g U V D t R u y s i v j q p ∈
      theory M z := by
  have dom : dominates M (M.tm.eval x ![z]) := (pull_bounds M z x cutoffCoordinate queryBound).mp hi
  have supply := (pull M z x (rankRequest.supplyGuard rankRequest.tailOrder)).mpr
    (dom.ordinary_supply RHEndpointUnit.cutoff)
  exact of_derivation (ipra_uses [source,target,supply])
    (comparison_of_supply rankRequest rankRequest.tailOrder x f g y s i v j q p (le_add_left _ _))

#print axioms comparison_of_supply
#print axioms dominatesAt.point_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
