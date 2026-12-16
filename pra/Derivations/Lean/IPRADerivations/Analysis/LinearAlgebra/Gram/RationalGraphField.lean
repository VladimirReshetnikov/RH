import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphCommute
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphScalar

/-! # Linearity descends from the graph

The section need only be rational. Applying a basis scalar
before or after the induced map gives the same map on the
graph, and the section makes that comparison exhaustive. -/

set_option autoImplicit false
set_option maxHeartbeats 840000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_iff_comm_blockBasis)
open RationalBlockTriangular (matAdd zeroMat subst_matAdd subst_zeroMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h A B R U K X b d r G H L F V : PTm n}

theorem graph_linear (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a b d h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a b d h B)
    (hr : Γ ⊢[PRAAx] isBlockAlgMat E a r d h R)
    (graph : Γ ⊢[PRAAx] matEq (matMul U A (b*h) (b*h) (d*h))
      (matAdd B (matMul K R (b*h) (r*h) (d*h)) (b*h) (d*h)) (b*h) (d*h))
    (sec : Γ ⊢[PRAAx] matEq (matMul A X (b*h) (d*h) (b*h)) (identityMat (b*h)) (b*h) (b*h))
    (ker : Γ ⊢[PRAAx] matEq (matMul R X (r*h) (d*h) (b*h)) (zeroMat (r*h) (b*h)) (r*h) (b*h)) :
    Γ ⊢[PRAAx] isBlockAlgMat E a b b h U := by
  apply (isBlockAlgMat_iff_comm_blockBasis _ _ _ _ _ _ alg).iffMpr
  ipra_enter [hi] with [alg,ha,hb,hr,graph,sec,ker] using [subst_isCommRatAlg,subst_isBlockAlgMat,
    subst_matEq,subst_matMul,subst_matAdd,subst_identityMat,subst_zeroMat,subst_blockMetric,subst_entry]
  exact graph_commute graph sec ker (scalar_commute alg ha hi) (scalar_commute alg hb hi)
    (scalar_commute alg hr hi)

theorem field_map (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a b d h A)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a b d h B)
    (hr : Γ ⊢[PRAAx] isBlockAlgMat E a r d h R)
    (bal : Γ ⊢[PRAAx] balance H G A B R L (b*h) (d*h) (r*h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (b*h)))
    (ax : Γ ⊢[PRAAx] matEq (matMul A X (b*h) (d*h) (b*h)) F (b*h) (b*h))
    (rx : Γ ⊢[PRAAx] matEq (matMul R X (r*h) (d*h) (b*h)) (zeroMat (r*h) (b*h)) (r*h) (b*h))
    (inv : Γ ⊢[PRAAx] matEq (matMul V F (b*h) (b*h) (b*h)) (identityMat (b*h)) (b*h) (b*h)) :
    let U := induced B X V (b*h) (d*h)
    let K := errorMap G B L X V (b*h) (d*h) (r*h)
    Γ ⊢[PRAAx] represents G H U K A B R (b*h) (d*h) (r*h) ⋏ isBlockAlgMat E a b b h U := by
  have map := of_lift bal nz ax rx inv
  have sec := graph_section ax rx inv
  exact .andI map (graph_linear alg ha hb hr map.andE₂ sec.andE₁ sec.andE₂)

#print axioms field_map

end LeanProofs.IPRA.Analysis.RationalMetricGraph
