import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDiscriminant

/-! Choose the principal level from the computed different at the query, with no extra discriminant term or inequality among the sample inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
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
open CyclotomicProgramTable (cyclotomicRow)
open CyclotomicRowsEulerRows (differentRows)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelDifferentNorm (discriminant normMagnitude)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open TerminalRateSelected (limit selected)
open TerminalVacuumCyclotomicExactness (exact_through)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} {A B : PTm 1}

def fieldPrime (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) :=
  level s cutoffCoordinate t (fieldDiscriminant s)

theorem prime_of_supply (r : Request) (t B : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let s := r.movingInputs
    [r.supplyGuard t] ⊢[PRAAx]
      certified s cutoffCoordinate (movingOrder t) B (fieldDiscriminant s) := by
  intro s
  have src := r.supply_sources t
  have bounds := field_of_supply r t hN
  exact selected s _ _ _ _ src.andE₁ src.andE₂ Prf.hyp0.andE₂.andE₂
    (selected_query r hN).andE₂.andE₁.wk Prf.hyp0.andE₂.andE₁
    bounds.andE₁ bounds.andE₂.andE₁

theorem dominates.different (h : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    differentDivides r.movingInputs ∈ theory M x := by
  intro r
  exact close (maximal M x) (prepend (h.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
    (field_of_supply r _ (le_add_left _ _)).andE₂.andE₂

theorem dominates.certifiedPrime (h : dominates M x) (y B : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    certified s cutoffCoordinate (movingOrder r.tailOrder) B (fieldDiscriminant s) ∈ theory M x := by
  intro r s
  exact close (maximal M x) (prepend (h.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
    (prime_of_supply r _ _ (le_add_left _ _))

theorem dominates.fieldWindow (h : dominates M x) (y B : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let t := movingOrder r.tailOrder
    TerminalRateSchedule.window (data s cutoffCoordinate t B (fieldPrime s t)) ∈ theory M x :=
  And.right (And.right (And.right (h.certifiedPrime y B)))

#print axioms prime_of_supply
#print axioms dominates.different
#print axioms dominates.certifiedPrime
#print axioms dominates.fieldWindow

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
