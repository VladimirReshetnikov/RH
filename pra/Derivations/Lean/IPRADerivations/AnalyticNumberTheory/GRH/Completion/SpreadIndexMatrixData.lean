import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionWidth
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness

/-! # Computing the common scale in the orbit witness

The two projection estimates imply positive trace before the prime
tests. An expansion in translations then determines its denominator
as a ratio of traces. The prime programs use this same computed
factor both for the weighted projection and for the restricted lift. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalCyclicAction (traceExpansion traceFactor normalize_trace_expansion)
open RationalIntegralProjection (traceWeights)
open RationalLocalClearing (weightedSum)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (matTrace metricGram)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy (ProjectionData)
open RationalSymmetricFactorization (symmetric positivePivots)
open SpreadColumnBasis (sumMetric sourceBase)
open SpreadRamifiedOrbit (numerical_bounds)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)

variable {Γ : List (Fm PTm 1)}

namespace OrbitMatrices

variable (b : OrbitMatrices) (S : Inputs) (t v : PTm 1)

def projector := matMul b.E b.F b.target b.target b.target

def characterScale :=
  let χ := traceWeights b.translations b.projector b.target b.order b.actionCode
  traceFactor b.projector (weightedSum b.translations χ b.target b.order b.actionCode) b.target

def characterExpansion (c : PTm 1) :=
  traceExpansion b.translations b.translations b.projector b.projector c b.target b.target
    b.order b.actionCode b.actionCode

def estimates :=
  orbitInputs S cutoffCoordinate t b.translations b.product b.inverse b.first b.second b.orbit
    b.G b.H b.E b.F b.Z b.scale b.order b.target b.width v b.actionCode b.groupCode

theorem trace_bound
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (gs : Γ ⊢[PRAAx] symmetric b.G b.target) (gp : Γ ⊢[PRAAx] positivePivots b.G b.target)
    (width : Γ ⊢[PRAAx] le one b.width)
    (orbit : Γ ⊢[PRAAx] b.estimates S t v) :
    Γ ⊢[PRAAx] le (num 199*b.width) (num 200*v) ⋏ nonzero (matTrace b.projector b.target) := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have size := (numerical_bounds S cutoffCoordinate t sources.andE₁ sources.andE₂ places).andE₁
  dsimp only [estimates,orbitInputs] at orbit
  ipra_rcases orbit as ⟨hs,hp,pr,tr,_,_,_,first,second,ref,_⟩
  have rate := ProjectionData.width_rate gs gp hs hp pr tr size first second ref
  exact .andI rate (ProjectionData.trace_nonzero width tr rate)

end OrbitMatrices

namespace OrbitWitness

variable (w : OrbitWitness) (S : Inputs) (t D : PTm 1) (a : LocalFrame 2)

def withProjection :=
  let b := w.maps
  let tests := a.data b.translations b.projector b.target b.order b.actionCode b.characterScale
    b.Z b.target b.width
  { w with src := { w.src with tests := tests } }

def projectionData :=
  let u := w.src
  let b := w.maps
  let o := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
  let z := interior S cutoffCoordinate t D
  let f := o.placeCount
  matEq (sumMetric u.shape u.rows u.cell (pw (succ z) f * u.classes))
    (metricGram b.G b.Z b.target b.width) b.width b.width ⋏
  b.estimates S t w.frame.trace.columns ⋏
  a.uniform (sourceIndex o) b.translations u.shape u.rows u.cell u.Y u.X u.size f
    (sourceBase u.size f u.height) z u.classes b.measurement b.rows b.target b.order b.actionCode
    b.characterScale b.Z b.width

theorem matrixData_of_projection (c : PTm 1)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (basic : Γ ⊢[PRAAx] w.basicData)
    (tests : Γ ⊢[PRAAx] w.projectionData S t D a)
    (expansion : Γ ⊢[PRAAx] w.maps.characterExpansion c) :
    Γ ⊢[PRAAx] (w.withProjection a).matrixData S t D := by
  dsimp only [projectionData] at tests
  ipra_rcases tests as ⟨form,orbit,localData⟩
  dsimp only [basicData] at basic
  ipra_rcases basic as ⟨_,_,gs,gp,_,width⟩
  have bound := w.maps.trace_bound S t _ sources large gs gp width orbit
  have scale := normalize_trace_expansion bound.andE₂ expansion
  exact .andI form (.andI orbit (everyPrime_of_orbit orbit scale.andE₁ scale.andE₂ localData))

#print axioms OrbitMatrices.trace_bound
#print axioms matrixData_of_projection

end OrbitWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
