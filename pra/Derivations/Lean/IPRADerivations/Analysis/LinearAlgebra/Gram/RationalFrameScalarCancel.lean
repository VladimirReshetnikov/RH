import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarCompose
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransition

/-! # Cancel a nonsingular scalar-linear map on the left -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_mul integer_neg integer_add)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {W G H L X Y D A B M q p b : PTm n}

variable {K T h t : PTm n}

theorem cancel_nonsingular (nz : Γ ⊢[PRAAx] nonzero (determinant X q))
    (e : Γ ⊢[PRAAx] matEq (matMul X Y q q t) (matMul X B q q t) q t) :
    Γ ⊢[PRAAx] matEq Y B q t := by
  have undo (Z : PTm n) := matEq_trans (matEq_symm (matMul_assoc (ratInv X q) X Z q q q t))
    (matEq_trans (matMul_congr_left Z q q t (ratInv_mul_left X q nz)) (matMul_id_left Z q t))
  exact matEq_trans (matEq_symm (undo Y))
    (matEq_trans (matMul_congr_right _ q q t e) (undo B))

theorem respects_cancel (nz : Γ ⊢[PRAAx] nonzero (determinant X q))
    (x : Γ ⊢[PRAAx] respects K L X q h)
    (y : Γ ⊢[PRAAx] respects K T (matMul X Y q q q) q h) :
    Γ ⊢[PRAAx] respects L T Y q h :=
  cancel_nonsingular nz (matEq_trans (matEq_symm (matMul_assoc X Y T q q q (q*h)))
    (matEq_trans y (matEq_symm (extend_intertwine Y q x))))

theorem respects_transition (nz : Γ ⊢[PRAAx] nonzero (determinant X q))
    (x : Γ ⊢[PRAAx] respects K L X q h) (y : Γ ⊢[PRAAx] respects K T Y q h) :
    Γ ⊢[PRAAx] respects L T (transition X Y q) q h :=
  respects_cancel nz x (respects_congr y (matEq_symm (transition_right Y nz)))

#print axioms respects_cancel
#print axioms respects_transition

end LeanProofs.IPRA.Analysis.RationalSplitColumn
