import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartObserved
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectHeightReserve

/-! # Sampling after the determinant is fixed

Use the fixed field to choose the powered determinant, its denominator
and the required price. Only then choose a mesh for the two lists on
each side. The input to the local tests is independent of both the
extra precision and the mesh refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 84000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (Frame)
open PrincipalSlots (groupSize)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open GaussianRootSchedule (binaryLength)
open TerminalDeterminantProduct (observedDemand energyCap)
open TerminalLatticeSource (observed traceCost)
open TerminalLiftBranchCost (markedTrace)
open TerminalLiftCredit (adjusted)
open TerminalRateObservations (precision)
open TerminalRateSchedule (price)
open TerminalSourceCredit (count)
open TerminalTraceGram renaming Data → TraceData
open TerminalTraceOne (selectedBudget)

structure PoolPlan where
  grid : PTm 1
  powerIndex : PTm 1
  degreeIndex : PTm 1
  support : PTm 1
  polynomial : PTm 1
  left : PoolSide
  right : PoolSide
  localRows : LiftRows

namespace PoolPlan

variable (a : PoolPlan) (q : Request) (b extra refinement : PTm 1)

/-- Only the support size survives the frame and table updates. -/
def seed : TraceData 1 :=
  ⟨zero,zero,zero,zero,zero,zero,zero,zero,zero,zero,a.support,zero,zero⟩

def profile :=
  markedTrace q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
    {a.seed with classes := rowCount b (var 0), group := groupSize (var 0)}

def initial := framedOrbit q a.grid a.powerIndex a.degreeIndex zero (a.profile q b)

def rank :=
  let S := q.movingInputs
  (a.initial q b).selectedRank S (movingOrder q.tailOrder) (fieldDiscriminant S)

def rows := (a.initial q b).frame.trace

def input :=
  let w := a.initial q b
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let J := a.localRows
  let U := fixedField a.left a.right (a.rows q b) a.polynomial (a.rank q b)
  TerminalIndexNorm.input (principalData q q.tailOrder (succ a.grid)) (succ a.powerIndex)
    (w.scheduledSteps S t (fieldDiscriminant S)) w.maps.width J.gamma J.volume U J.basis

def value :=
  let f := a.input q b
  scalarPower (f.field.q (a.rank q b)) f.power

def extent := count (principalData q q.tailOrder (succ a.grid)) + succ (denominatorOf (a.value q b))

def demand :=
  let S := q.movingInputs
  let r := a.rank q b
  observedDemand S (movingOrder q.tailOrder) (succ a.grid) (fieldDiscriminant S)
    (a.value q b) ((a.input q b).chart r).clearing r

def fee :=
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  price S cutoffCoordinate t (succ a.grid) (fieldPrime S t) (fieldDiscriminant S) (a.demand q b) (a.extent q b)

def charge :=
  let S := q.movingInputs
  let c := a.fee q b
  adjusted S cutoffCoordinate (movingOrder q.tailOrder) (succ a.grid) (fieldDiscriminant S) c.mesh c.horizon

def heights :=
  let m := succ a.degreeIndex
  let H := groupSize (var 0) + (a.left.height a.polynomial m + a.right.height a.polynomial m)
  sampleHeights (a.rows q b) a.polynomial H

/-- The energy allowance is independent of the marking search and the mesh. -/
def allowance := energyCap q.movingInputs (movingOrder q.tailOrder) (succ a.grid)

def budget := unitBudget ((a.charge q b).H*binaryLength (a.allowance q))

def requested :=
  let p := a.charge q b
  let r := a.rank q b
  precision (a.rows q b) r (a.heights q b) (selectedBudget p r (a.budget q b)) p.H (succ extra)

def mesh :=
  let m := succ a.degreeIndex
  let F := a.polynomial
  let T := a.requested q b extra
  traceCost F m (groupSize (var 0)*T) + (a.left.stages F m T + a.right.stages F m T) + refinement

def sampled :=
  let μ := a.mesh q b extra refinement
  sampleField a.left a.right (a.rows q b) a.polynomial (a.rank q b) μ

def test (M : PRAModel) (z : M.V) (f : Frame) (y : PoolSide) :=
  let S := q.movingInputs
  let μ := a.mesh q b extra refinement
  let d := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d with generator := observed a.polynomial d.degree μ}
  let c := a.fee q b
  y.estimates M z w S (movingOrder q.tailOrder) (succ a.grid) (fieldDiscriminant S)
    c.mesh c.horizon b f a.polynomial μ (a.requested q b extra)

end PoolPlan
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
