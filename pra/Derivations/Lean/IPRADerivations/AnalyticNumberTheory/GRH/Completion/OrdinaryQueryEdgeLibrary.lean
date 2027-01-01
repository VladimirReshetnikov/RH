import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPathPlans
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPolynomialBank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPolynomialWidths

/-! # From lists of polynomial matrices to path libraries

The degree, class frame and initial diagram determine the shapes.
The root demand uses the tolerance of the fully transformed plan
and is independent of the subsequent sample mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 93000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianUnitProductApproximation (precision positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalConstantEvaluation (sumPrecision sumPrecision_positive)
open RationalMonicMatrixTerms (paths pathsDemand)
open TerminalLatticeSample (limit)
open TerminalLatticeSource (radius)
open TerminalLiftBranchCost (pathWidths sourcePrecision response_positive)
open TerminalLiftResidual (productPrecision_pos)

def widths (q : Request) := pathWidths q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)

def PoolSide.fromEdges (y : PoolSide) (q : Request) (b : PTm 1) (f : Frame) (F m : PTm 1) : PoolSide :=
  {y with values := paths F m (widths q) (nearRank cutoffCoordinate) y.values (pathCount f b)}

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b : PTm 1) (f : Frame)

def fromEdges : PoolPlan :=
  let m := succ a.degreeIndex
  let F := a.polynomial
  {a with left := a.left.fromEdges q b f F m, right := a.right.fromEdges q b f F m}

def edgePrecision (y : PoolSide) :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let d := a.rows q b
  let c := a.fee q b
  let v := monus d.columns (a.rank q b)
  let X := y.fromEdges q b f a.polynomial d.degree
  let R := (X.fromPaths q b f d.degree).fromSums q d.coordinates d.degree
  let δ := precision (limit a.polynomial d.degree R.values) (columnPrecision q (succ a.grid) c.mesh c.horizon v d)
  sumPrecision (pathCount f b) (sourcePrecision S cutoffCoordinate t d.coordinates δ)

def edgeCost (y : PoolSide) :=
  let F := a.polynomial
  let m := succ a.degreeIndex
  pathsDemand F m (widths q) (nearRank cutoffCoordinate) y.values (pathCount f b) (radius F m)
    (a.edgePrecision q b f y)

theorem edgePrecision_pos (y : PoolSide) (guard : q.supplyGuard q.tailOrder ∈ theory M z) :
    le one (a.edgePrecision q b f y) ∈ theory M z := by
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let d := a.rows q b
  let c := a.fee q b
  let v := monus d.columns (a.rank q b)
  have get : ∀ {φ : Fm PTm 1}, ([q.supplyGuard q.tailOrder] ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  ipra_derive [src := get (q.supply_sources q.tailOrder),big := get (q.supply_large q.tailOrder)]
  have pos := response_positive S cutoffCoordinate t (succ a.grid) (fieldDiscriminant S) c.mesh c.horizon v
    d.rows src.andE₁ src.andE₂ big (Common.one_le_succ _)
  exact sumPrecision_positive _ (productPrecision_pos _ _ _
    (positive _ (Common.one_le_mul _ _ (Common.one_le_succ _) pos)))

#print axioms edgePrecision_pos

end PoolPlan

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
