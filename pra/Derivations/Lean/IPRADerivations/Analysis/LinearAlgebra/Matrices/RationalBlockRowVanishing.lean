import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # A left-invertible zero matrix has no columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_id matTrace_zero matTrace_congr_matEq)
open RationalOrthogonalBasis (natCode_inj)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_of_zero_inverse {L A m h : PTm n}
    (left : Γ ⊢[PRAAx] matEq (matMul L A h m h) (identityMat h) h h)
    (vanish : Γ ⊢[PRAAx] matEq A (zeroMat m h) m h) :
    Γ ⊢[PRAAx] h ≐ zero := by
  have eq := matEq_trans (matEq_symm left)
    (matEq_trans (matMul_congr_right L h m h vanish) (matMul_zero_right h m h L))
  exact natCode_inj (rationalEq_of_eq ((matTrace_id h).eqSymm.eqTrans
    ((matTrace_congr_matEq eq).eqTrans (matTrace_zero h))))

#print axioms zero_of_zero_inverse

end LeanProofs.IPRA.Analysis.RationalBlockRank
