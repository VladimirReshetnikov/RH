import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryEnvelope
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Restricting a matrix approximation along a factorization -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1360000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedLength

open_ipra
open RationalEntryHeight (height envelope)
open RationalMatrixAlgebra (matEq matMul matEq_symm matMul_replace_right)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B K I R U Q c m r d h a : PTm n}

/-- Given BK = I, restrict an approximation cU to Q(RB) along K.
The error factor depends only on K and its number of rows. -/
theorem restriction_error (fac : Γ ⊢[PRAAx] matEq (matMul B K r d h) I r h)
    (err : Γ ⊢[PRAAx] entries (matSub (scaleMat Q (matMul R B m r d) m d)
      (scaleMat c U m d) m d) m d a) :
    Γ ⊢[PRAAx] entries (matSub (scaleMat Q (matMul R I m r h) m h)
      (scaleMat c (matMul U K m d h) m h) m h) m h (d*(a*succ (height K d h))) := by
  have eq := matEq_symm (matMul_replace_right R m fac)
  refine entries_congr ?_ (entries_mul err (envelope K d h))
  ipra_mat_expr [eq]

#print axioms restriction_error

end LeanProofs.IPRA.Analysis.RationalEmbeddedLength
