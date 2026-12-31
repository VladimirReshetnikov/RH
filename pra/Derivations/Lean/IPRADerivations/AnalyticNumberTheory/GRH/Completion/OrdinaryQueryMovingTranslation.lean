import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTranslationInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRankCovers

/-! # Local translation tests for the ordinary query

The principal norm and its generator come from the same supply bound
as the rank programs. Both the original action and the residue entry
use these choices at every pair of occupied addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 69000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (movingPoint moving_level traceLevel principalNorm pointEvaluation point_evaluation)
open TerminalLiftLevel (generator)

def queryEvaluation (r : Request) (h : PTm 1) (F G f g : PTm 2)
    (U V D t R u y B s i v j q p n₀ : PTm 1) :=
  let w := r.movingInputs
  let a := movingOrder h
  pointEvaluation F G f g w.twist cutoffCoordinate U V D t R u (principalNorm w cutoffCoordinate a)
    y B s i v j q p n₀ (generator w cutoffCoordinate a)

variable {F G : PTm 2} {U V D t R u : PTm 1}

theorem trace_level_of_supply (r : Request) (h : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let s := r.movingInputs
    let a := movingOrder h
    traceLevel [r.supplyGuard h] s.twist cutoffCoordinate (principalNorm s cutoffCoordinate a)
      (generator s cutoffCoordinate a) :=
  moving_level r.movingInputs cutoffCoordinate (movingOrder h) (query_modulus r)
    (r.supply_sources h) Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ (query_twist_residue r hN).wk

theorem evaluation_of_supply (r : Request) (h : PTm 1) (f g : PTm 2)
    (y B s i v j q p n₀ : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let d := r.movingInputs.twist
    [movingPoint G d cutoffCoordinate V R u, movingPoint F d cutoffCoordinate U D t,
      r.supplyGuard h] ⊢[PRAAx] queryEvaluation r h F G f g U V D t R u y B s i v j q p n₀ := by
  intro d
  have res := query_twist_residue r hN
  have level := trace_level_of_supply r h hN
  exact point_evaluation f g y B s i v j q p n₀ res.wk.wk.wk Prf.hyp0.wk Prf.hyp0 level.wk.wk

theorem dominates.point_evaluation {M : PRAModel} {z : M.V} (dom : dominates M z)
    (f g : PTm 2) (y B s i v j q p n₀ : PTm 1)
    (target : movingPoint F rankRequest.movingInputs.twist cutoffCoordinate U D t ∈ theory M z)
    (source : movingPoint G rankRequest.movingInputs.twist cutoffCoordinate V R u ∈ theory M z) :
    queryEvaluation rankRequest rankRequest.tailOrder F G f g U V D t R u y B s i v j q p n₀ ∈
      theory M z :=
  of_derivation (ipra_uses [source,target,dom.ordinary_supply RHEndpointUnit.cutoff])
    (evaluation_of_supply rankRequest rankRequest.tailOrder f g y B s i v j q p n₀ (le_add_left _ _))

#print axioms trace_level_of_supply
#print axioms evaluation_of_supply
#print axioms dominates.point_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
