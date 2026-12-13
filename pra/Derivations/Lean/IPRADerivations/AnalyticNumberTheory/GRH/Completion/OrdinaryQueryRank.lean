import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryRank

/-! The original auxiliary width condition fails in the very same theories in which the link and mass tests hold. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans')
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open SpreadNeighborSeries.Rank (width)
open SpreadBesselScale (sourceRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)

variable {Γ : List (Fm PTm 1)}

def shortfall (s : PrimeRemainderPairedSourceConfiguration.Inputs) :=
  neg (le (width (fullCount s.leftModulus cutoffCoordinate)) (succ (sourceRank cutoffCoordinate)))

theorem shortfall_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard t] ⊢[PRAAx] shortfall r.movingInputs := by
  let s := r.movingInputs
  have src := r.supply_sources t
  have h6 := Common.succ_pos (Γ := [r.supplyGuard t]) (num 5)
  have six := dvd_trans' h6 (Common.succ_pos (num 18479))
    (dvd_of_eq' h6 (show [r.supplyGuard t] ⊢[PRAAx] num 18480 ≐ num 6*num 3080 by ipra_ring))
    (selected_query r hN).andE₂.andE₁.wk
  have large : [r.supplyGuard t] ⊢[PRAAx] le (cutoffWithPrincipal s (movingOrder t)) cutoffCoordinate :=
    le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂
  have places : [r.supplyGuard t] ⊢[PRAAx] le (cutoffWithPlaces s (movingOrder t)) cutoffCoordinate :=
    le_trans (le_add_right _ _) large
  ipra_obtain ⟨_,_,hx,_,_⟩ := SpreadBesselCofinal.base s _ _ src.andE₁ src.andE₂ places
  exact SpreadNeighborOrdinaryRank.insufficient _ _ src.andE₁.andE₁ six hx

theorem dominates.shortfall_at_query {M : PRAModel} {x : M.V} (h : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    shortfall r.movingInputs ∈ theory M x := by
  intro r
  exact close (maximal M x) (prepend (h.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
    (shortfall_of_supply r _ (le_add_left _ _))

#print axioms shortfall_of_supply
#print axioms dominates.shortfall_at_query

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
