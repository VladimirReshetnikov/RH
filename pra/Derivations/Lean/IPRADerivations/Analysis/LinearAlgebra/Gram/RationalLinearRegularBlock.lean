import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # The linear extension has blocks in the regular representation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_iff_comm_blockBasis)
open RationalMatrixAlgebra (subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg subst_blockMetric
  regRep_stdCol inRegAlg_congr_matEq inRegAlg_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h : PTm n}

theorem linear_block (V u v : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u v h (linear E V u v h) := by
  apply (isBlockAlgMat_iff_comm_blockBasis _ _ _ _ _ _ alg).iffMpr
  ipra_enter [hi] with [alg] using [subst_isCommRatAlg,subst_matEq,subst_matMul,subst_linear,
    subst_blockMetric,subst_entry]
  exact linear_scalar _ _ _ alg.andE₁
    (inRegAlg_congr_matEq (regRep_stdCol _ _ _ hi) (inRegAlg_regRep _ _ _ _ alg.andE₁))

#print axioms linear_block

end LeanProofs.IPRA.Analysis.RationalSplitColumn
