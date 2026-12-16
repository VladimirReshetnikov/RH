import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRootWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkCofinal

/-! All arithmetic tests for the dimension comparison at the computed cyclotomic discriminant. The selected prime is unchanged when the observation of π is refined. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

variable {Γ : List (Fm PTm 1)}

variable (r : Request) (t : PTm 1)

theorem bracket_of_supply (j : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (late : [r.supplyGuard t] ⊢[PRAAx] le (piPrecision r.movingInputs cutoffCoordinate) j) :
    let s := r.movingInputs
    [r.supplyGuard t] ⊢[PRAAx]
      piBracketConclusion s cutoffCoordinate (movingOrder t) (fieldDiscriminant s) j := by
  intro s
  have src := r.supply_sources t
  exact CoprimeStagesLevel.selected_level_at_cyclotomic s _ _ j src.andE₁ src.andE₂
    Prf.hyp0.andE₂.andE₂ (selected_query r hN).andE₂.andE₁.wk Prf.hyp0.andE₂.andE₁ late

theorem link_with_fields (j W : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (late : [r.supplyGuard t] ⊢[PRAAx] le (piPrecision r.movingInputs cutoffCoordinate) j)
    (pos : [r.supplyGuard t] ⊢[PRAAx] le one W) :
    let s := r.movingInputs
    [r.supplyGuard t] ⊢[PRAAx] SpreadLinkCofinal.fields s cutoffCoordinate (movingOrder t) ⋏
      result s cutoffCoordinate (movingOrder t) (fieldDiscriminant s) j W := by
  intro s
  have src := r.supply_sources t
  have bounds := field_of_supply r t hN
  have orig := (selected_query r hN).andE₂.andE₁
  have large : [r.supplyGuard t] ⊢[PRAAx] le (cutoffWithPrincipal s (movingOrder t)) cutoffCoordinate :=
    le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂
  have all := cofinal_all_available_of_tower supplyThreshold tower_supply s _ _
    src.andE₁ src.andE₂ large (sixteen_of_orig _ orig.wk) Prf.hyp0.andE₂.andE₁
    (le_trans (le_add_left _ _) Prf.hyp0.andE₂.andE₂)
  exact SpreadLinkCofinal.certified s _ _ _ j W src.andE₁ src.andE₂ large orig.wk Prf.hyp0.andE₂.andE₁
    bounds.andE₁ bounds.andE₂.andE₁ late pos all (bracket_of_supply r t j hN late)

theorem link_of_supply (j W : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (late : [r.supplyGuard t] ⊢[PRAAx] le (piPrecision r.movingInputs cutoffCoordinate) j)
    (pos : [r.supplyGuard t] ⊢[PRAAx] le one W) :
    let s := r.movingInputs
    [r.supplyGuard t] ⊢[PRAAx] result s cutoffCoordinate (movingOrder t) (fieldDiscriminant s) j W := by
  intro s
  exact (link_with_fields r t j W hN late pos).andE₂

#print axioms link_with_fields
#print axioms bracket_of_supply
#print axioms link_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
