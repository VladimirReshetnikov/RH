import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDiscriminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerLower

/-! The computed discriminant at the query satisfies the lower estimate with no sample hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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
open OrdinaryInvolutionQueryRule.Request (movingInputs)
open PrimeRemainderAdmissibleRanks (fieldExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans')

variable {Γ : List (Fm PTm 1)}

def fieldPower (s : PrimeRemainderPairedSourceConfiguration.Inputs) (k : ℕ) :=
  pw (pw cutoffCoordinate (num k)) (levelPower (fullCount s.leftModulus cutoffCoordinate))

theorem field_lower (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let s := r.movingInputs
    [r.supplyGuard t] ⊢[PRAAx] le (fieldPower s 11) (fieldDiscriminant s) := by
  intro s
  have hd := (r.supply_sources t).andE₁.andE₁
  have h6 := Common.succ_pos (Γ := [r.supplyGuard t]) (num 5)
  have six := dvd_trans' h6 (Common.succ_pos (num 18479))
    (dvd_of_eq' h6 (show [r.supplyGuard t] ⊢[PRAAx] num 18480 ≐ num 6*num 3080 by ipra_ring))
    (selected_query r hN).andE₂.andE₁.wk
  have hx := le_trans (pw_one_le Common.one_le_two _)
    (le_trans (le_add_right _ _) (r.supply_large t))
  exact CyclotomicTower.lower s.leftModulus s.twist cutoffCoordinate hd six hx
    (field_of_supply r t hN).andE₁

theorem dominates.root_lower {M : PRAModel} {x : M.V} (h : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    le (fieldPower s 11) (fieldDiscriminant s) ∈ theory M x := by
  intro r s
  exact close (maximal M x) (prepend (h.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
    (field_lower r _ (le_add_left _ _))

#print axioms field_lower
#print axioms dominates.root_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
