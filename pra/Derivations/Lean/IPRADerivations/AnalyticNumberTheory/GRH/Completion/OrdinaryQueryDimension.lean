import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborQuarterCoordinate

/-! Only the marked geometry and the cardinality estimates remain in the dimension comparison at the selected prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend)
open NearRowsCofinal (cutoffCoordinate)
open SignedGammaWindowSelection.Grid (scalarAt)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadNeighborQuarter (Charts comparison at_coordinate)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff windowWidth)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelModulus (progressionModulus)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (halfGap sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open SpreadLinkFactors (numerator denominator)
open FinalLevelPlaceCount (fullCount)

variable {Γ : List (Fm PTm 1)}

def dimensionStep (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) (c : Charts) (R d L B C : PTm 1) :=
  let X := cutoffCoordinate
  let b := cofinalBase s X t
  let M := progressionModulus s.leftModulus s.twist X
  let v := windowWidth s X t
  comparison c R d L b (first s.twist M b v) (second s.twist M b v) (fieldPrime s t)
    (sourceRank X) (rank (nearRank X)) (offWeight X (farCutoff s X t) b)
    (length (fixedPlaces s X t)) (halfGap X) B C X (fieldDiscriminant s) (massPower s)

theorem dimension_of_clocks (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) (c : Charts) (R d L B C : PTm 1)
    (base : s.leftModulus = num 18480) (h : Γ ⊢[PRAAx] synchronized s t) :
    let m := dimensionStep s t c R d L B C
    Γ ⊢[PRAAx] m.geometry ⟶ m.counts ⟶ m.conclusion := by
  intro m
  let X := cutoffCoordinate
  let b := cofinalBase s X t
  let M := progressionModulus s.leftModulus s.twist X
  let v := windowWidth s X t
  let f := fullCount s.leftModulus X
  have step := at_coordinate (Γ := m.counts :: m.geometry :: Γ) c R d L b (first s.twist M b v) (second s.twist M b v)
    (fieldPrime s t) (sourceRank X) (rank (nearRank X)) (offWeight X (farCutoff s X t) b)
    (length (fixedPlaces s X t)) (halfGap X) (numerator (fieldDiscriminant s) f (rootScale s) (piStep s))
    (denominator (rootScale s) (piStep s)) B C X (fieldDiscriminant s) (rootScale s) (massPower s)
  have e : fullCount (num 18480) X = f := congrArg (fun d => fullCount d X) base.symm
  dsimp only at step
  rw [e] at step
  ipra_enter [geom,card]
  exact step h.andE₁.wk.wk h.andE₂.andE₁.wk.wk h.andE₂.andE₂.wk.wk geom card

theorem query_modulus (r : Request) : r.movingInputs.leftModulus = num 18480 := by
  simp only [OrdinaryInvolutionQueryRule.Request.movingInputs, NearRowsBlockGrid.liftInputs,
    OrdinaryInvolutionQueryRule.Request.queryPairedSource, NearRowsBlockGrid.lift,
    RHContourQuery.lift, scalarAt, OrdinaryInvolutionLogEulerRows.modulus, PTm.subst_num]

theorem dominates.dimension {M : PRAModel} {x : M.V} (h : dominates M x)
    (y : PTm 1) (c : Charts) (R d L B C : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let m := dimensionStep r.movingInputs (movingOrder r.tailOrder) c R d L B C
    (m.geometry ⟶ m.counts ⟶ m.conclusion) ∈ theory M x := by
  intro r m
  exact close (maximal M x) (prepend (h.synchronize y) (by simp [Uses] : Uses (theory M x) []))
    (dimension_of_clocks _ _ c R d L B C (query_modulus r) Prf.hyp0)

#print axioms dimension_of_clocks
#print axioms query_modulus
#print axioms dominates.dimension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
