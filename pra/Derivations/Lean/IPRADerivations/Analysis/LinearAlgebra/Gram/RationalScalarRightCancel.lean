import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarCancel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRectangularAction

/-! # Right cancellation for rectangular scalar-linear maps -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalKroneckerProduct (matKron_id)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K L T X Y q u h : PTm n}

theorem respects_identity (L q h : PTm n) :
    Γ ⊢[PRAAx] respects L L (identityMat q) q h :=
  matEq_trans (matMul_id_left L q (q*h))
    (matEq_symm (matEq_trans (matMul_congr_right L q (q*h) (q*h) (matKron_id q h))
      (matMul_id_right L q (q*h))))

theorem respects_inverse (nz : Γ ⊢[PRAAx] nonzero (determinant Y q))
    (y : Γ ⊢[PRAAx] respects L T Y q h) :
    Γ ⊢[PRAAx] respects T L (ratInv Y q) q h :=
  respects_cancel nz y (respects_congr (respects_identity L q h) (matEq_symm (ratInv_mul_right Y q nz)))

theorem respectsRect_cancel_right (nz : Γ ⊢[PRAAx] nonzero (determinant Y q))
    (y : Γ ⊢[PRAAx] respectsRect L T Y q q h)
    (xy : Γ ⊢[PRAAx] respectsRect K T (matMul X Y u q q) u q h) :
    Γ ⊢[PRAAx] respectsRect K L X u q h :=
  respectsRect_congr (respectsRect_mul xy (respects_inverse nz y))
    (matEq_trans (matMul_assoc X Y (ratInv Y q) u q q q)
      (matEq_trans (matMul_congr_right X u q q (ratInv_mul_right Y q nz)) (matMul_id_right X u q)))

#print axioms respectsRect_cancel_right

end LeanProofs.IPRA.Analysis.RationalSplitColumn
