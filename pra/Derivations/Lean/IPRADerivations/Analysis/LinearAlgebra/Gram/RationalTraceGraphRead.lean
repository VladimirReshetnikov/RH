import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphDiagram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedMotions

/-! # Substitute the stored row variables into the graph presentation -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockMatrices (subst_hcatMat subst_vcatMat)
open RationalBlockTriangular (subst_zeroMat subst_matNeg)
open RationalGraphKernel (first second pad)
open RationalIntegralPlane (generatorRows subst_standardColumns)
open RationalIntegralProjection (paddedMap subst_rank subst_map)
open RationalIntegralSplitting (subst_head)
open RationalMatrixAlgebra (subst_matMul subst_identityMat)
open RationalMetricGraph (Coordinates)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalStarAlgebraTraceForm (subst_basisTraceGram subst_blockMetric)

variable {n : ℕ}

theorem read_graph_lift (l : TraceLift 2) (z : FrameModel 2) (T g X m h : PTm 2) (w u : PTm n) :
    (onGraph l z T g X m h).read w u = onGraph (l.read w u) (readFrame z w u)
      (inst2 T w u) (inst2 g w u) (inst2 X w u) (inst2 m w u) (inst2 h w u) := by
  simp [onGraph,TraceLift.graph,TraceLift.read,readFrame,FrameModel.constraints,
    FrameModel.projected,FrameModel.traceImage,FrameModel.traceHead,Coordinates.system,
    Coordinates.exchangeWith,Coordinates.compose,Coordinates.weighted,inst2,one,two,subst_vcatMat,
    subst_matMul,subst_head,subst_ratInv,subst_blockMetric,first,second,pad,subst_hcatMat,
    subst_identityMat,subst_zeroMat,subst_matNeg,TraceProgram.generatorMap,generatorRows,
    RationalIntegralPlane.jointProjection,
    paddedMap,subst_rank,subst_map,subst_standardColumns]

namespace MotionPair

def installGraphs (z : MotionPair n) (d : TraceDiagram n) (h : PTm n) :=
  d.withGraphs (z.integralModel z.X h zero) (z.integralModel z.Y h zero) z.X z.Y z.u h

theorem read_install_graphs (z : MotionPair 2) (d : TraceDiagram 2) (h : PTm 2) (w u : PTm n) :
    (z.installGraphs d h).read w u = (z.read w u).installGraphs (d.read w u) (inst2 h w u) := by
  simp only [installGraphs,withGraphs,TraceDiagram.read,read_graph_lift,read_integral_model,inst2,
    subst_basisTraceGram]
  rfl

#print axioms read_install_graphs

end MotionPair

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
