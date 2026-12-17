import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitComparison

/-! # A single arithmetic test for a proposed orbit and trace frame

The period, rank and measured columns are computed from the source
and the orbit. The test contains no scalar estimate or rank fraction.
It can be used either in a derivation or at a point of a model. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalCyclicAction (retained)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RationalMatrixAlgebra (matMul matEq)
open RationalSymmetricFactorization (symmetric positivePivots)
open RootFreeGreedyRank (greedyStepCount199)
open ScalarElevenCofinal (scalarAtCutoff11)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SpreadColumnBasis (scalarMoves sumWidth sumMetric boxesByColour sourceBase)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalProjectedEnergy (ProjectionData OrbitTests)
open TerminalSourceFamilyTable (familyAt tableSize)
open TerminalIndexStack (MixedData)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalRateAccount (chart geometry rates)
open TerminalRateExactFees (Arch)
open TerminalRateSelected (limit)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalJoinNearBound (baseLogNum baseLogDen)
open TerminalLatticeSample (Margins fieldInput liveEntries dimensions grid estimates frameChecks fixed)
open TerminalTraceGram (Data)

structure OrbitMatrices where
  translations : PTm 2
  product : PTm 2
  inverse : PTm 2
  first : ProjectionData 1
  second : ProjectionData 1
  orbit : OrbitTests 1
  G : PTm 1
  H : PTm 1
  E : PTm 1
  F : PTm 1
  Z : PTm 1
  scale : PTm 1
  order : PTm 1
  target : PTm 1
  width : PTm 1
  actionCode : PTm 1
  groupCode : PTm 1
  measurement : PTm 1
  rows : PTm 1

structure OrbitSource where
  shape : PTm 1
  rows : PTm 1
  cell : PTm 1
  Y : PTm 1
  X : PTm 1
  size : PTm 1
  classes : PTm 1
  height : PTm 1
  box : PTm 1
  tests : PrimeData 2

structure OrbitFrame where
  trace : Data 1
  cut : PTm 1
  arch : Arch
  margin : Margins
  J : PTm 1
  V : PTm 1
  u : PTm 1
  i : PTm 1
  j : PTm 1
  l : PTm 1
  power : PTm 1
  gamma : PTm 2
  volume : PTm 2
  change : MixedData 2

structure OrbitWitness where
  M : PTm 1
  maps : OrbitMatrices
  src : OrbitSource
  frame : OrbitFrame

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def scheduledSteps :=
  let b := w.maps
  let a := w.src
  let n := cutoffCoordinate
  let f := (data S n t w.M (level S n t D)).placeCount
  let T := scalarMoves a.shape a.rows a.cell (interior S n t D) f a.classes
  greedyStepCount199 w.frame.trace.columns (retained b.H T b.width f)
    (baseLogNum S n t w.M) (baseLogDen S n t w.M)

private def selectedParam :=
  let b := w.maps
  let a := w.src
  let n := cutoffCoordinate
  let f := (data S n t w.M (level S n t D)).placeCount
  let proj := matMul b.E b.F b.target b.target b.target
  let Y := pool a.shape a.rows a.cell a.Y a.X a.size f (interior S n t D)
    a.classes proj b.Z b.target b.width
  greedy199Param b.G zero Y b.target b.width b.actionCode

def selectedRank :=
  let b := w.maps
  greedyRank (translateBlockBody b.translations) b.G b.order b.target b.width
    (w.selectedParam S t D) (w.scheduledSteps S t D)

def selectedW :=
  let b := w.maps
  let B := greedyBasis (translateBlockBody b.translations) b.G b.order b.target b.width
    (w.selectedParam S t D) (w.scheduledSteps S t D)
  matMul b.measurement B b.rows b.target (w.selectedRank S t D)

def basicData :=
  let b := w.maps
  le one w.M ⋏ le one w.frame.power ⋏ symmetric b.G b.target ⋏ positivePivots b.G b.target ⋏
    le one b.order ⋏ le one b.width

def sourceShape :=
  let a := w.src
  let n := cutoffCoordinate
  let f := (data S n t w.M (level S n t D)).placeCount
  let z := interior S n t D
  lt a.cell (tableSize a.shape) ⋏ le one (length (familyAt a.shape a.rows a.cell)) ⋏
    le one a.size ⋏ le one a.height ⋏
    (w.maps.width ≐ sumWidth a.shape a.rows a.cell (pw (succ z) f * a.classes)) ⋏
    le a.rows (f*a.size) ⋏ boxesByColour a.shape a.cell f a.box

def matrixData :=
  let a := w.src
  let b := w.maps
  let n := cutoffCoordinate
  let o := data S n t w.M (level S n t D)
  let z := interior S n t D
  let f := o.placeCount
  let v := w.frame.trace.columns
  let proj := matMul b.E b.F b.target b.target b.target
  (matEq (sumMetric a.shape a.rows a.cell (pw (succ z) f * a.classes))
      (metricGram b.G b.Z b.target b.width) b.width b.width ⋏
    orbitInputs S n t b.translations b.product b.inverse b.first b.second b.orbit b.G b.H b.E b.F b.Z
      b.scale b.order b.target b.width v b.actionCode b.groupCode ⋏
    everyPrime (sourceIndex o) b.translations a.shape a.rows a.cell a.Y a.X a.size f
      (sourceBase a.size f a.height) z a.classes b.measurement b.rows b.target b.order b.actionCode
      proj b.Z b.width a.tests)

def orbitData := w.basicData ⋏ w.sourceShape S t D ⋏ w.matrixData S t D

def traceData :=
  let e := w.frame
  let r := w.selectedRank S t D
  let rate := rates e.arch (denominator S cutoffCoordinate t w.M) e.trace.columns
  fieldInput e.trace e.cut r ⋏ liveEntries e.trace e.cut r e.j e.l ⋏ dimensions e.trace r rate ⋏
    le (grid e.trace e.cut r rate e.margin) e.u ⋏ estimates e.trace e.cut r rate e.margin e.u ⋏
    frameChecks e.trace e.cut r e.margin e.J e.V e.u e.i

def localReadings :=
  let b := w.maps
  let e := w.frame
  let r := w.selectedRank S t D
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  readings o e.power (w.scheduledSteps S t D) b.width b.width e.gamma e.volume
    (fixed e.trace e.cut r) (w.selectedW S t D) b.rows r e.change

def rateGeometry :=
  let b := w.maps
  let e := w.frame
  let r := w.selectedRank S t D
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  let C := chart e.trace e.cut r o e.power (w.scheduledSteps S t D) b.width b.width e.gamma e.volume
  geometry S t w.M D r e.trace.columns C e.arch

def checks :=
  w.basicData ⋏ w.sourceShape S t D ⋏ w.matrixData S t D ⋏
  w.traceData S t D ⋏ w.localReadings S t D ⋏ w.rateGeometry S t D

theorem scalar {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (limit S cutoffCoordinate))
    (h : Γ ⊢[PRAAx] w.checks S t D) :
    Γ ⊢[PRAAx] le one w.M ⋏ scalarAtCutoff11 S t w.M := by
  let b := w.maps
  let a := w.src
  let e := w.frame
  dsimp only [checks,basicData,sourceShape,matrixData,traceData] at h
  ipra_rcases h as ⟨basic,shape,maps,frame,localData,pay⟩
  ipra_rcases basic as ⟨hM,hP,sym,piv,hN,width⟩
  ipra_rcases shape as ⟨cell,occupied,hk,hh,dim,rows,boxes⟩
  ipra_rcases maps as ⟨form,orbit,tests⟩
  ipra_rcases frame as ⟨field,live,dims,hu,upper,valid⟩
  refine .andI hM ?_
  exact scalar11_of_orbit S t w.M D b.translations b.product b.inverse b.first b.second b.orbit
    b.G b.H b.E b.F b.Z b.scale b.order b.target b.width b.actionCode b.groupCode b.measurement b.rows
    a.shape a.rows a.cell a.Y a.X a.size a.classes a.height a.box e.trace e.cut e.arch e.margin
    e.J e.V e.u e.i e.j e.l e.power e.gamma e.volume e.change left right sources large div hM hP
    bounds sym piv hN width cell occupied hk hh dim rows boxes form orbit tests field live dims hu
    upper valid localData pay

#print axioms scalar

end OrbitWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
