import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Commuting a block-linear map with a single basis scalar -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_iff_comm_blockBasis)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (isCommRatAlg blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h u v A i : PTm n}

theorem scalar_commute (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] matEq (matMul A (blockMetric (entry E i) v h) (u*h) (v*h) (v*h))
      (matMul (blockMetric (entry E i) u h) A (u*h) (u*h) (v*h)) (u*h) (v*h) := by
  have basis := (isBlockAlgMat_iff_comm_blockBasis E a u v h A alg).iffMp ha
  ipra_elim basis at i with [hi] using [subst_matEq,subst_matMul,subst_blockMetric,subst_entry]

#print axioms scalar_commute

end LeanProofs.IPRA.Analysis.RationalMetricGraph
