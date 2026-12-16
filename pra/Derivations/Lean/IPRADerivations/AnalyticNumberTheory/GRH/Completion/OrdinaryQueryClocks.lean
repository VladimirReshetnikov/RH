import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLink
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassClocks

/-! Choose the precision for the entire rank interval before looking at any shell. The mass and the link estimates use opposite roundings of the same root and π. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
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
open FinalLevelCofinalPower (piPrecision piBracketConclusion)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal cofinalBase)
open PrimeWindowSupplyCofinal (cofinal_all_available_of_tower)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrimeWindowTowerFinalSupply (tower_supply)
open SelectedLevelFinalPrime (sixteen_of_orig)
open SpreadLinkCofinal (result)
open SpreadLinkRatio (lifts)
open SpreadLinkChosenPrime (rank)
open SpreadBesselScale (sourceRank)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadMassClocks (clocks measured top bottom)
open SpreadLinkFactors (numerator denominator)
open FinalLevelPiBracket (precision)

variable {Γ : List (Fm PTm 1)}

variable (s : PrimeRemainderPairedSourceConfiguration.Inputs)

def massPower := fullCount s.leftModulus cutoffCoordinate *
  (sourceRank cutoffCoordinate+lifts (rank (nearRank cutoffCoordinate)))

def rootScale := succ (two*massPower s)
def piStep := piPrecision s cutoffCoordinate + precision (massPower s)

def synchronized (t : PTm 1) :=
  let f := fullCount s.leftModulus cutoffCoordinate
  let D := fieldDiscriminant s
  let a := massPower s
  let W := rootScale s
  let j := piStep s
  result s cutoffCoordinate t D j W ⋏ le one D ⋏
    clocks (numerator D f W j) (denominator W j) (top D f W a) (bottom W a) a

theorem fields_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard t] ⊢[PRAAx] SpreadLinkCofinal.fields r.movingInputs cutoffCoordinate (movingOrder t) :=
  (link_with_fields r t (piStep r.movingInputs) (rootScale r.movingInputs) hN
    (le_add_right _ _) (Common.one_le_succ _)).andE₁

theorem clocks_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard t] ⊢[PRAAx] synchronized r.movingInputs (movingOrder t) := by
  let u := r.movingInputs
  have pos : [r.supplyGuard t] ⊢[PRAAx] le one (rootScale u) := Common.one_le_succ _
  have tests := link_of_supply r t (piStep u) (rootScale u) hN (le_add_right _ _) pos
  have bounds := field_of_supply r t hN
  have hf := tests.andE₁.andE₂.andE₂.andE₂.andE₁
  exact .andI tests (.andI bounds.andE₁
    (measured _ _ _ _ _ _ hf bounds.andE₁ bounds.andE₂.andE₁ pos
      (le_succ_self _) (le_add_left _ _)))

theorem dominates.synchronize {M : PRAModel} {x : M.V} (h : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    synchronized r.movingInputs (movingOrder r.tailOrder) ∈ theory M x := by
  intro r
  exact close (maximal M x) (prepend (h.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
    (clocks_of_supply r _ (le_add_left _ _))

#print axioms fields_of_supply
#print axioms clocks_of_supply
#print axioms dominates.synchronize

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
