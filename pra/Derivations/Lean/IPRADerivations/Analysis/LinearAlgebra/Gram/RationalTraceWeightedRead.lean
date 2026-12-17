import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedDiagram

/-! # Substitute the row variables into both weighted lifts -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockMatrices (subst_subMat subst_vcatMat)
open RationalIntegralSplitting (subst_head)
open RationalMatrixAlgebra (subst_matMul)
open RationalMetricGraph (Coordinates)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalStarAlgebraTraceForm (subst_basisTraceGram subst_blockMetric)

variable {n : ℕ}

theorem read_weighted (l : TraceLift 2) (z : FrameModel 2) (T g m h : PTm 2) (w u : PTm n) :
    (l.fromWeighted z T g m h).read w u = (l.read w u).fromWeighted
      (readFrame z w u) (inst2 T w u) (inst2 g w u) (inst2 m w u) (inst2 h w u) := by
  simp [TraceLift.fromWeighted,TraceLift.slice,TraceLift.read,readFrame,FrameModel.constraints,
    FrameModel.projected,FrameModel.traceImage,FrameModel.traceHead,Coordinates.system,
    Coordinates.exchangeWith,Coordinates.compose,Coordinates.weighted,inst2,one,subst_vcatMat,
    subst_matMul,subst_head,subst_subMat,subst_ratInv,subst_blockMetric]

theorem read_weighted_diagram (d : TraceDiagram 2) (x y : FrameModel 2) (m h : PTm 2) (w u : PTm n) :
    (d.withWeighted x y m h).read w u = (d.read w u).withWeighted
      (readFrame x w u) (readFrame y w u) (inst2 m w u) (inst2 h w u) := by
  simp only [withWeighted,read,read_weighted,inst2,subst_basisTraceGram]

#print axioms read_weighted_diagram

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
