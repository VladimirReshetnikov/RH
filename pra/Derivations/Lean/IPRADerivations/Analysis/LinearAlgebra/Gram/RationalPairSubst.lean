import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairLattice

/-! # Substitution through the joint lattice and its discriminant -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra

namespace RationalImageIntersection

open RationalBlockMatrices (subst_hcatMat subst_vcatMat)
open RationalBlockTriangular (subst_zeroMat)
open RationalIntegralProjection (subst_rank subst_readMap)
open RationalMatrixAlgebra (subst_matMul)

ipra_subst tests [subst_matMul,subst_readMap,subst_rank]
ipra_subst basis [RationalSaturation.subst_restricted,subst_tests,RationalSaturation.subst_basis,subst_rank]
ipra_subst directSum [subst_vcatMat,subst_hcatMat,subst_zeroMat]
ipra_subst joint [subst_basis,subst_vcatMat,subst_directSum]

end RationalImageIntersection

namespace RationalCommonIndex

ipra_subst pairValue [PairedDiscriminants.subst_magnitude,RationalGramFactors.subst_disc,
  RationalImageIntersection.subst_joint]

#print axioms subst_pairValue

end RationalCommonIndex

end LeanProofs.IPRA.Analysis
