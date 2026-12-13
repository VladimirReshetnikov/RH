import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicExactness

/-! Use the computed cyclotomic row and its Euler derivative at the moving conductor. Exact division gives both the bounds for prime selection and divisibility of the norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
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

def fieldDiscriminant (s : PrimeRemainderPairedSourceConfiguration.Inputs) :=
  let q := conductor s.leftModulus cutoffCoordinate
  let f := fullCount s.leftModulus cutoffCoordinate
  let Φ := cyclotomicRow q
  discriminant Φ (differentRows Φ f) s.twist f

def differentDivides (s : PrimeRemainderPairedSourceConfiguration.Inputs) :=
  let q := conductor s.leftModulus cutoffCoordinate
  let f := fullCount s.leftModulus cutoffCoordinate
  let Φ := cyclotomicRow q
  dvd (normMagnitude Φ (differentRows Φ f) f) (pw q f)

theorem field_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let s := r.movingInputs
    let D := fieldDiscriminant s
    [r.supplyGuard t] ⊢[PRAAx] le one D ⋏ le D (limit s cutoffCoordinate) ⋏ differentDivides s := by
  intro s D
  let q := conductor s.leftModulus cutoffCoordinate
  let f := fullCount s.leftModulus cutoffCoordinate
  have src := r.supply_sources t
  have orig := (selected_query r hN).andE₂.andE₁
  have hf := (cofinal_weight_guards s cutoffCoordinate (movingOrder t) one
    src.andE₁ src.andE₂ (le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂) orig.wk).andE₂.andE₁
  have hq := (cofinal_cutoff_bounds s _ _ src.andE₁ src.andE₂ (r.supply_large t)).andE₂.andE₁
  have hd := le_trans Common.one_le_two src.andE₁.andE₂.andE₁.andE₁
  have rows := CyclotomicExactLevel.divides_at_phi q hf (exact_through q)
  exact CyclotomicProgramCyclotomicLevel.discriminant_of_cyclotomic_program q s.twist f
    hf hq hd rows.andE₁ rows.andE₂

#print axioms field_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
