import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedEstimate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceChartSizes

/-! # Compute the section, action and residual at a trace frame

The frame stores the integral matrix before applying the trace.
The section uses the weighted equations. Both exchanged projections
and the equations for the action use the original chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank)
open RationalIntegralSplitting (head)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm blockMetric)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace FrameModel

def traceHead (z : FrameModel n) (T p h d : PTm n) :=
  let r := z.blocks*h
  let x := z.chart.weighted T z.blocks h d
  head (x.system (x.compose z.motion p h d r) r r d) (r+r) d

def traceImage (z : FrameModel n) (T p h d : PTm n) :=
  matMul (z.projected p h d) (z.traceHead T p h d) (p+h) d (p+h)

def reversed (z : FrameModel n) (p h d : PTm n) :=
  (z.chart.compose z.motion p h d (z.blocks*h)).exchangeWith z.chart p h d

def traceAction (z : FrameModel n) (T p h d : PTm n) :=
  induced (z.reversed p h d) (z.traceHead T p h d) (ratInv (z.traceImage T p h d) (p+h)) (p+h) d

def traceMultiplier (z : FrameModel n) (T p h d : PTm n) :=
  let r := z.blocks*h
  let w := z.chart.dualWeighted T z.blocks h d
  w.multiplier (w.compose z.motion p h d r) r r d

def traceResidual (z : FrameModel n) (T H p h d : PTm n) :=
  let r := z.blocks*h
  errorMap H (z.reversed p h d) (z.traceMultiplier T p h d) (z.traceHead T p h d)
    (ratInv (z.traceImage T p h d) (p+h)) (p+h) d (r+r)

theorem weighted_projection (z : FrameModel n) (T p h d : PTm n) :
    let r := z.blocks*h
    let x := z.chart.weighted T z.blocks h d
    x.exchangeWith (x.compose z.motion p h d r) p h d = z.projected p h d := by
  simp only [Coordinates.weighted,Coordinates.exchangeWith,Coordinates.compose,projected]

/-- The full minor represents the rational minor with denominator N^h.
Use the same denominator for the term and the column index. -/
def fullMinor (z : FrameModel n) (p h d N : PTm n) :=
  let r := z.blocks*h
  let Y := z.chart.pulled z.motion p h d r
  TracePair.productMinor (z.chart.products Y N h r d) z.blocks h

def clearedIndex (z : FrameModel n) (B d w N h : PTm n) := pw N h * z.index B d w h

end FrameModel

namespace TraceProgram

def activeColumns (p : TraceProgram n) (z : FrameModel n) (B u w N h : PTm n) :=
  let d := u*h
  let k := p.g*h
  let r := z.blocks*h
  let a := r+r
  let Y := z.chart.pulled z.motion k h d r
  let M := z.chart.products Y N h r d
  integerRect z.coords w a ⋏ le (rank B d w) a ⋏
    matEq (z.chart.isotropicPair z.motion k h d r) (matMul B z.coords d w a) d a ⋏
    nonzero (determinant M (r+h))

def columnGeometry (p : TraceProgram n) (z : FrameModel n) (B u w N h : PTm n) :=
  let d := u*h
  let r := z.blocks*h
  let Y := z.chart.pulled z.motion (p.g*h) h d r
  p.activeColumns z B u w N h ⋏ integerRect (matMul z.chart.constraint Y r d (r+h)) r (r+h) ⋏
    integerRect (scaleMat (natCode N) (matMul z.chart.negPart Y h d (r+h)) h (r+h)) h (r+h)

def frameGeometry (p : TraceProgram n) (z : FrameModel n) (B u w N h : PTm n) :=
  let T := basisTraceGram p.E p.C h
  let W := traceForm T z.metric u h
  let d := u*h
  let k := p.g*h
  let r := z.blocks*h
  let a := r+r
  let x := z.chart.weighted T z.blocks h d
  let D := Coordinates.model (blockMetric T p.g h) (scaleMat (natCode N) T h h) k h r
  matEq (metricGram W z.motion d d) W d d ⋏
    matEq (metricGram D (x.chart k h d r) (k+h+a) d) W d d ⋏
    p.columnGeometry z B u w N h

def weightedFrame (p : TraceProgram n) (z : FrameModel n) (B u w N h : PTm n) :=
  let T := basisTraceGram p.E p.C h
  let W := traceForm T z.metric u h
  let d := u*h
  p.linear z u h ⋏ isBlockAlgMat p.E p.a u u h z.metric ⋏ integerMatrix z.metric d ⋏
    magnitude (determinant z.metric d) ≐ one ⋏ symmetric W d ⋏
    p.frameGeometry z B u w N h

def weightedGraph (p : TraceProgram n) (z : FrameModel n) (u N h : PTm n) :=
  let T := basisTraceGram p.E p.C h
  let H := p.metric N h
  let k := p.g*h
  let d := u*h
  let r := z.blocks*h
  let U := z.traceAction T k h d
  represents H H U (z.traceResidual T H k h d) (z.projected k h d) (z.reversed k h d)
    (z.constraints k h d) (k+h) d (r+r) ⋏ isBlockAlgMat p.E p.a (p.g+one) (p.g+one) h U

def weightedVolume (p : TraceProgram n) (z : FrameModel n) (B u w N h L : PTm n) :=
  let T := basisTraceGram p.E p.C h
  let k := p.g*h
  let b := k+h
  let d := u*h
  let r := z.blocks*h
  let X := z.traceHead T k h d
  let F := z.traceImage T k h d
  let D := disc (p.metric N h) F b b
  let j := z.clearedIndex B d w N h
  integerRect X d b ⋏ matEq (matMul (z.constraints k h d) X (r+r) d b) (zeroMat (r+r) b) (r+r) b ⋏
    matEq (matMul (ratInv F b) F b b b) (identityMat b) b b ⋏ le one j ⋏
    le (pw (frameIndex B d w*j) two * magnitude D) (pw (z.fullMinor k h d N*L) two * denominatorOf D)

theorem trace_nonsingular {T G u h : PTm n}
    (it : Γ ⊢[PRAAx] integerMatrix T h) (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (nt : Γ ⊢[PRAAx] nonzero (determinant T h))
    (unit : Γ ⊢[PRAAx] magnitude (determinant G (u*h)) ≐ one) :
    Γ ⊢[PRAAx] nonzero (determinant (traceForm T G u h) (u*h)) := by
  have eq := (trace_magnitude it ig).eqTrans
    ((congrMul (.eqRefl _) unit).eqTrans (Common.mul_one_right _))
  exact le_congr (.eqRefl _) eq.eqSymm (pw_one_le nt u)

#print axioms trace_nonsingular

end TraceProgram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
