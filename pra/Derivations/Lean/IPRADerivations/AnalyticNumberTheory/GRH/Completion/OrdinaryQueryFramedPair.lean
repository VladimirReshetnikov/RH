import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedPool

/-! # One mesh for both sides of the ordinary framed lift

Fix the two polynomial lists and the support lists before taking the
observations. Only the dimensions, heights and charge enter the requested
precision. The grid therefore covers the pure traces and both pairs of
mixed trace lists without consulting the responses. -/

set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 112000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Occupied)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame rankCount)
open PrincipalSlots (groupSize)
open TerminalGainArchCofinal (level)
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_refl)
open TerminalLatticeSource (integers observed traceCost)
open TerminalLiftBranchCost (markedTrace)
open TerminalLiftCredit (adjusted)
open TerminalLiftSamples (shortPair)
open TerminalLocalHeight (Budget)
open TerminalRateBudget (rates)
open TerminalRateObservations (precision)
open TerminalRateSchedule (price)
open TerminalTraceGenerator (regular)
open TerminalTraceGram renaming Data → TraceData
open TerminalTraceOne (units selectedBudget)

/-- Only the short-column charge is nonzero before installing the selected covolume. -/
def unitBudget (cost : PTm 1) : Budget :=
  let z := ZT.ofNat zero
  ⟨z,ZT.ofNat cost,z,z,z,z,z,z,z⟩

theorem framed_pair {M : PRAModel} {z : M.V} (q : Request) (m n e L : PTm 1) (d : TraceData 1)
    (F demand N b extra refinement Q : PTm 1) (f : Frame) (y y' : PoolSide)
    (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (occupied : Occupied M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) (var 0)) b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (int : integers F (succ e) ∈ theory M z) (rank : TerminalEulerRank.test F (succ e) ∈ theory M z)
    (hs : le one d.support ∈ theory M z) :
    let x : PTm 1 := var 0
    let S := q.movingInputs
    let t := movingOrder q.tailOrder
    let D := fieldDiscriminant S
    let fee := price S cutoffCoordinate t (succ m) (level S cutoffCoordinate t D) D demand N
    let p := adjusted S cutoffCoordinate t (succ m) D fee.mesh fee.horizon
    let profile := {d with classes := rowCount b x, group := groupSize x}
    let initial := framedOrbit q m n e L (markedTrace S cutoffCoordinate t profile)
    let r := initial.selectedRank S t D
    let rows := initial.frame.trace
    let H := groupSize x + (y.height F (succ e) + y'.height F (succ e))
    let h := sampleHeights rows F H
    let W := selectedBudget p r (unitBudget (p.H*binaryLength Q))
    let T := precision rows r h W p.H (succ extra)
    let pure := traceCost F (succ e) (groupSize x*T)
    let μ := pure + (y.stages F (succ e) T + y'.stages F (succ e) T) + refinement
    let w := framedOrbit q m n e L {rows with generator := observed F (succ e) μ}
    let d := w.frame.trace
    let U := pairData (y.table d r F μ) (y'.table d r F μ) x d r
    shortPair M z U h r Q →
    y.estimates M z w S t (succ m) D fee.mesh fee.horizon b f F μ T →
    y'.estimates M z w S t (succ m) D fee.mesh fee.horizon b f F μ T →
    (regular d.generator d.degree ⋏ ((units U).field r).norms r
      (rates W p.H (monus d.columns r))) ∈ theory M z := by
  intro x S t D fee p profile initial r rows H h W T pure μ w d' U short left right
  have ht : le one T ∈ theory M z := by
    ipra_derive []
    exact le_trans (Common.one_le_succ extra) (le_add_left _ _)
  have check (side : PoolSide)
      (fine : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (side.stages F (succ e) T) μ)
      (cap : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (side.height F (succ e)) H) :=
    side.verified q m n e L profile F μ H demand N b T f gen hx occupied hN guard int rank ht
      (of_derivation .nil fine) (of_derivation .nil cap)
  let program (side : PoolSide) := side.program w S t (succ m) D fee.mesh fee.horizon
  refine framed_norms q m n e L profile F μ H demand N b extra Q (y.table d' r F μ) (y'.table d' r F μ)
    (program y) (program y') f (unitBudget (p.H*binaryLength Q)) gen hx occupied hN guard int rank hs
    (of_derivation .nil (le_add_right _ _)) ?_ ?_ ?_ short ?_ ?_
  · ipra_derive []
    exact le_trans (le_add_right _ _) (le_add_right _ _)
  · ipra_derive []
    exact .andI (le_refl one) (.andI (le_refl one) (.andI (zle_refl _) (zle_refl _)))
  · exact of_derivation .nil (zle_refl _)
  · exact check y (le_trans (le_add_right _ _) (le_trans (le_add_left _ _) (le_add_right _ _)))
      (le_trans (le_add_right _ _) (le_add_left _ _)) left
  · exact check y' (le_trans (le_add_left _ _) (le_trans (le_add_left _ _) (le_add_right _ _)))
      (le_trans (le_add_left _ _) (le_add_left _ _)) right

#print axioms framed_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
