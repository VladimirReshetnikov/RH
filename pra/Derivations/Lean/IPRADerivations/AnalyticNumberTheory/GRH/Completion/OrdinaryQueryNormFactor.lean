import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFactorAgreement

/-! # The principal factor as a regular element of the query order

The repeated conjugate action commutes with regular isometries.
Retain the norm identity for interpreting the row condition as
divisibility by the original generator. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 76000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation pull pull_bounds)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (atLevel inst1_E inst1_a inst1_dimension movingFactor moving_factor)
open TerminalLiftLevel (generator selected_factors)

namespace PrincipalSlots

def principalAction :=
  let s := rankRequest.movingInputs
  let π := generator s cutoffCoordinate (movingOrder rankRequest.tailOrder)
  (movingFactor s.twist cutoffCoordinate π).action

theorem selected_norm :
    let U := atLevel rankRequest.movingInputs.twist cutoffCoordinate
    [rankRequest.supplyGuard rankRequest.tailOrder] ⊢[PRAAx]
      RationalNormRows.pair principalAction conjugate (two*places) (first*second) ⋏
        inRegAlg U.E U.a (two*places) conjugate := by
  let q := rankRequest
  let s := q.movingInputs
  let t := q.tailOrder
  let X := cutoffCoordinate
  let j := movingOrder t
  let J := fieldDiscriminant s
  let Δ := [q.supplyGuard t]
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have cert := prime_of_supply q t one hN
  have res : Δ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239 := (query_twist_residue q hN).wk
  have facts := selected_factors s X j one J res cert
  have a := moving_factor X res facts.andE₂.andE₂.andE₂.andE₂
  exact .andI a.andE₁ a.andE₂.andE₂.andE₁

end PrincipalSlots

open PrincipalSlots (first second principalAction conjugate degree)

variable {M : PRAModel} {z : M.V} {x : PTm 1}

theorem dominatesAt.principal_norm (hi : dominatesAt M z x) :
    let U := atLevel (inst1 rankRequest.movingInputs.twist x) (inst1 cutoffCoordinate x)
    (RationalNormRows.pair (inst1 principalAction x) (inst1 conjugate x) (degree x) (inst1 first x * inst1 second x) ⋏
      inRegAlg U.E U.a (degree x) (inst1 conjugate x)) ∈ theory M z := by
  have dom : dominates M (M.tm.eval x ![z]) := (pull_bounds M z x cutoffCoordinate queryBound).mp hi
  have supply := (pull M z x (rankRequest.supplyGuard rankRequest.tailOrder)).mpr
    (dom.ordinary_supply RHEndpointUnit.cutoff)
  have f := of_derivation (ipra_uses [supply]) (PrincipalSlots.selected_norm.subst ![x])
  rw [Fm.subst_and,RationalNormRows.subst_pair,subst_inRegAlg,PTm.subst_mul ![x] first second] at f
  dsimp only [degree]
  rw [← inst1_E,← inst1_a,← inst1_dimension]
  exact f

#print axioms PrincipalSlots.selected_norm
#print axioms dominatesAt.principal_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
