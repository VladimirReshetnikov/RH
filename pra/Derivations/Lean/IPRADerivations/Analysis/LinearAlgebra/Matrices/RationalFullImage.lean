import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction

/-! # Full image of an independent family in a rank factorization

Suppose W factors as B C through r coordinates. If W X has r
independent columns, the square coordinate matrix C X is invertible.
Its inverse applied to C expresses all of W in the family W X. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W B C X L a b r : PTm n}

def recover (C X b r : PTm n) :=
  matMul (ratInv (matMul C X r b r) r) C r r b

ipra_subst recover [subst_ratInv,subst_matMul]

theorem full_image
    (fac : Γ ⊢[PRAAx] matEq (matMul B C a r b) W a b)
    (ind : Γ ⊢[PRAAx] matEq (matMul L (matMul W X a b r) r a r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (matMul (matMul W X a b r) (recover C X b r) a r b) W a b := by
  let T := matMul C X r b r
  let R := ratInv T r
  have image := matEq_trans (matEq_symm (matMul_assoc B C X a r b r))
    (matMul_congr_left X a b r fac)
  have left := matEq_trans (matMul_assoc L B T r a r r)
    (matEq_trans (matMul_congr_right L r a r image) ind)
  have inv := ratInv_mul_right T r (nonzero_det_of_left_inverse _ _ _ left)
  have read := matEq_trans (matEq_symm (matMul_assoc T R C r r r b))
    (matEq_trans (matMul_congr_left C r r b inv) (matMul_id_left C r b))
  exact matEq_trans (matMul_congr_left _ a r b (matEq_symm image))
    (matEq_trans (matMul_assoc B T _ a r r b)
      (matEq_trans (matMul_congr_right B a r b read) fac))

#print axioms full_image

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
