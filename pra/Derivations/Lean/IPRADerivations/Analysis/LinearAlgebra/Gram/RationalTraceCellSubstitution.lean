import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSharedCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairSubst
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSplitting

/-! # Substitution through the complementary section calculation -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (subst_transpose)
open RationalBlockMatrices (subst_hcatMat subst_vcatMat subst_subMat)
open RationalBlockPartitions (subst_lower)
open RationalBlockTriangular (subst_zeroMat subst_matNeg)
open RationalImageIntersection (subst_directSum)
open RationalIntegralProjection (subst_rank subst_sectionOf)
open RationalMatrixAlgebra (subst_matMul subst_identityMat)
open RationalMatrixTraceAndProjectors (subst_matSub)

namespace RationalTailSystem

ipra_subst front [subst_subMat]
ipra_subst system [subst_subMat,subst_matNeg,subst_hcatMat]
ipra_subst solution [RationalInnerInverse.subst_coordinates,subst_system,subst_subMat]
ipra_subst prefixRows [subst_matMul,subst_lower,subst_solution]

end RationalTailSystem

namespace RationalIntegralSplitting

ipra_subst rest [RationalKernelComplement.subst_complement,subst_sectionOf,subst_matMul,subst_rank]

end RationalIntegralSplitting

namespace RationalFrameIndex

ipra_subst removeColumns [subst_matSub,subst_matMul]

end RationalFrameIndex

namespace RationalBorderMetric

ipra_subst pairRows [subst_matMul,subst_transpose]
ipra_subst jointRows [subst_vcatMat,RationalIntegralProjection.subst_map]
ipra_subst jointSection [subst_hcatMat,RationalFrameIndex.subst_removeColumns,subst_sectionOf]

end RationalBorderMetric

namespace RationalMetricGraph.Coordinates

ipra_subst signedColumns [subst_matNeg,subst_subMat]
ipra_subst signedLists [subst_hcatMat,subst_signedColumns]
ipra_subst sharedTails [subst_matMul,subst_signedLists,subst_directSum,
  RationalBorderedColumns.tailBlock,subst_vcatMat,subst_identityMat]
ipra_subst listSelection [subst_directSum,RationalBorderedColumns.initial,subst_vcatMat,
  subst_identityMat,subst_zeroMat]
ipra_subst listPair [subst_matMul,subst_signedLists,subst_listSelection]

end RationalMetricGraph.Coordinates

namespace RationalIntegralPlane

ipra_subst cellSection [RationalMetricGraph.Coordinates.subst_sharedTails,
  RationalFrameIndex.subst_basis,RationalFrameIndex.subst_reader,
  RationalMetricGraph.Coordinates.subst_listPair,subst_hcatMat,RationalFrameIndex.subst_removeColumns,
  RationalBorderMetric.subst_pairRows,RationalIntegralSplitting.subst_rest,
  RationalBorderMetric.subst_jointSection,RationalBorderMetric.subst_jointRows]

end RationalIntegralPlane

namespace PairedDiscriminants.TraceProgram

ipra_subst sharedSection [RationalIntegralPlane.subst_cellSection,
  RationalTailSystem.subst_prefixRows,RationalTailSystem.subst_front]

#print axioms subst_sharedSection

end PairedDiscriminants.TraceProgram
end LeanProofs.IPRA.Analysis
