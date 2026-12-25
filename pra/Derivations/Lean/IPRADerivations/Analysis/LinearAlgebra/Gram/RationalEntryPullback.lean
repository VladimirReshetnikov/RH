import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # An entry bound for a scaled bilinear form after substitution -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalEmbeddedLength

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y L s d h J H : PTm n}

/-- The same scale s is used for both forms. The bound grows only
with the dimension of the source form and the size of the map L. -/
theorem entries_pullback
    (eq : Γ ⊢[PRAAx] matEq Y (matMul (matMul (transpose L d h) X h d d) L h d h) h h)
    (b : Γ ⊢[PRAAx] entries (scaleMat s X d d) d d H)
    (l : Γ ⊢[PRAAx] entries L d h J) :
    Γ ⊢[PRAAx] entries (scaleMat s Y h h) h h (d*(J*(d*(H*J)))) := by
  refine entries_congr ?_ (entries_mul (entries_transpose l) (entries_mul b l))
  ipra_mat_expr [eq]

#print axioms entries_pullback

end LeanProofs.IPRA.Analysis.RationalEmbeddedLength
