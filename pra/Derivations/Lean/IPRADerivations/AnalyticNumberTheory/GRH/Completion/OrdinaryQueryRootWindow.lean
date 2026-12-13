import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRanks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSize

/-! Bound the root discriminant between the eleventh and twelfth powers of the actual cutoff. The proof works when the modulus and twist depend on a nonstandard query. -/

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
open OrdinaryInvolutionQueryRule.Request (movingInputs)
open PrimeRemainderAdmissibleRanks (fieldExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open CyclotomicTowerSize (floor subst_floor)
open NearRowsBlockGrid (lift liftInputs)
open TerminalRateSelected (limit)

variable {Γ : List (Fm PTm 1)}

theorem floor_lift (r : Request) :
    let s := r.movingInputs
    queryBound (floor r.queryPairedSource.leftModulus r.queryPairedSource.twist) =
      floor s.leftModulus s.twist := by
  simp only [queryBound,scalarAt,movingInputs,liftInputs,lift,subst_floor]

theorem dominates.conductor_bound {M : PRAModel} {x : M.V} (h : dominates M x) (r : Request) :
    let s := r.movingInputs
    le (conductor s.leftModulus cutoffCoordinate*s.twist) (pw cutoffCoordinate (num 12)) ∈ theory M x := by
  intro s
  have high := h.cutoff.ranks.2.2
  have step := high (floor r.queryPairedSource.leftModulus r.queryPairedSource.twist)
  rw [floor_lift r] at step
  have use := prepend h.cutoff.positive
    (prepend high.positive (prepend step (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) use (CyclotomicTowerSize.upper _ _ _ (item use 0)
    (item use 1) (le_of_lt (item use 2)))

theorem dominates.root_window {M : PRAModel} {x : M.V} (h : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let D := fieldDiscriminant s
    (le (fieldPower s 11) D ⋏ le D (fieldPower s 12)) ∈ theory M x := by
  intro r s D
  have supply := prepend (h.ordinary_supply y) (by simp [Uses] : Uses (theory M x) [])
  have cap : le D (limit s cutoffCoordinate) ∈ theory M x := close (maximal M x)
    supply (field_of_supply r r.tailOrder (le_add_left _ _)).andE₂.andE₁
  have use := prepend cap (prepend (h.conductor_bound r) (by simp [Uses] : Uses (theory M x) []))
  exact And.intro (h.root_lower y)
    (close (maximal M x) use (le_trans (item use 0) (pw_le_pw _ (item use 1))))

#print axioms floor_lift
#print axioms dominates.conductor_bound
#print axioms dominates.root_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
