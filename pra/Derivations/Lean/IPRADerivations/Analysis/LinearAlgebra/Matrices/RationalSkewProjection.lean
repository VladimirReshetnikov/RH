import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewCancel

/-! # Transferring a projected equality through an alternating pairing -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X K A E r : PTm n}

theorem recover_cross {L p : PTm n}
    (e : Γ ⊢[PRAAx] matEq (matMul P L p r p) E p p)
    (ex : Γ ⊢[PRAAx] matEq (matMul (transpose E p p) X p p r) X p r) :
    Γ ⊢[PRAAx] matEq (matMul (transpose L r p) (cross P X p r) p r r) X p r := by
  have dual := matEq_trans (matEq_symm (transpose_matMul P L p r p)) (transpose_congr_matEq e)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ X p r p r))
    (matEq_trans (matMul_congr_left X p p r dual) ex)

theorem project_kernel (nz : Γ ⊢[PRAAx] nonzero (determinant K r))
    (h : Γ ⊢[PRAAx] skew (cross P X r r) r)
    (hp : Γ ⊢[PRAAx] matEq (matMul K P r r r) (matMul P K r r r) r r)
    (pa : Γ ⊢[PRAAx] matEq (matMul P A r r r) (matMul E K r r r) r r)
    (ep : Γ ⊢[PRAAx] matEq (matMul E P r r r) P r r)
    (ex : Γ ⊢[PRAAx] matEq (matMul (transpose E r r) X r r r) X r r) :
    Γ ⊢[PRAAx] matEq (matMul X (matMul A P r r r) r r r) (matMul X K r r r) r r := by
  have apply_factor (Z : PTm n) := matEq_trans (matEq_symm (matMul_assoc P A Z r r r r))
    (matEq_trans (matMul_congr_left Z r r r pa) (matMul_assoc E K Z r r r r))
  have e := matEq_trans (apply_factor (ratInv K r))
    (matEq_trans (matMul_congr_right E r r r (ratInv_mul_right K r nz)) (matMul_id_right E r r))
  refine transfer_kernel h (recover_cross e ex) (matEq_trans (apply_factor P) ?_)
  exact matEq_trans (matMul_congr_right E r r r hp)
    (matEq_trans (matEq_symm (matMul_assoc E P K r r r r)) (matMul_congr_left K r r r ep))

#print axioms recover_cross
#print axioms project_kernel

end LeanProofs.IPRA.Analysis.RationalSkew
