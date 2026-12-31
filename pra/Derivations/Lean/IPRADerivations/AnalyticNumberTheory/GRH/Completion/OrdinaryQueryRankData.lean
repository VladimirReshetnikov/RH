import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTwistResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRankFamily

/-! # Selected rank data at the ordinary query

The supply bound covers the principal cutoff. Taking the computed field
discriminant gives one choice of level for every rank and prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalLiftLevel (selectedRankData)

theorem rank_data_of_supply (q : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let s := q.movingInputs
    [q.supplyGuard t] ⊢[PRAAx] selectedRankData s cutoffCoordinate (movingOrder t) (fieldDiscriminant s) := by
  intro s
  have orig : [q.supplyGuard t] ⊢[PRAAx] q.movingInputs.leftModulus ≐ num 18480 := by
    rw [query_modulus q]
    exact .eqRefl _
  have src := q.supply_sources t
  exact TerminalLiftLevel.selected_rank_data s cutoffCoordinate (movingOrder t) one (fieldDiscriminant s)
    orig (query_twist_residue q hN).wk src.andE₁ src.andE₂
    (le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂) (prime_of_supply q t one hN)

theorem dominates.selected_rank_data {M : PRAModel} {x : M.V} (dom : dominates M x) :
    let q := (ordinary RHEndpointUnit.cutoff).actual RHEndpointUnit.cutoff RHEndpointUnit.cutoff
    let s := q.movingInputs
    selectedRankData s cutoffCoordinate (movingOrder q.tailOrder) (fieldDiscriminant s) ∈ theory M x := by
  intro q s
  exact of_derivation (ipra_uses [dom.ordinary_supply RHEndpointUnit.cutoff])
    (rank_data_of_supply q q.tailOrder (le_add_left _ _))

#print axioms rank_data_of_supply
#print axioms dominates.selected_rank_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
