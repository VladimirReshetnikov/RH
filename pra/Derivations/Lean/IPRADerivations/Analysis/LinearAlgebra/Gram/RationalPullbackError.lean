import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryEnvelope
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Transporting a rectangular approximation through a factorization -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1360000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedLength

open_ipra
open RationalEntryHeight (height envelope)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm matMul_replace_right)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K W A Y R c β d h m k H : PTm n}

/-- If KW = A and Y = RA, a bound on cβ − RK transports to a bound
on cβW − Y. The factor depends only on W and its dimensions. -/
theorem pullback_error (fac : Γ ⊢[PRAAx] matEq (matMul K W k h d) A k d)
    (sum : Γ ⊢[PRAAx] matEq Y (matMul R A m k d) m d)
    (err : Γ ⊢[PRAAx] entries (matSub (scaleMat c β m h) (matMul R K m k h) m h) m h H) :
    Γ ⊢[PRAAx] entries (matSub (scaleMat c (matMul β W m h d) m d) Y m d)
      m d (h*(H*succ (height W h d))) := by
  have eq := matEq_trans sum (matEq_symm (matMul_replace_right R m fac))
  refine entries_congr ?_ (entries_mul err (envelope W h d))
  ipra_mat_expr [eq]

#print axioms pullback_error

end LeanProofs.IPRA.Analysis.RationalEmbeddedLength
