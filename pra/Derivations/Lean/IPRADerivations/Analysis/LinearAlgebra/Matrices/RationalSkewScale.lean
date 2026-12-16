import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSolution
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # Reflecting skew symmetry through a positive natural scale -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_right)
open RationalLevelBasis (cancel_scale)
open RationalLocalExceptional (scaleMat_add)
open RationalLocalInversion (scaleMat scaleMat_eq_mul_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M C p : PTm n}

theorem of_scale (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] skew (scaleMat (natCode M) C p p) p) : Γ ⊢[PRAAx] skew C p := by
  unfold skew at h ⊢
  refine cancel_scale hm (matEq_trans (scaleMat_add _ _ _ p p) ?_)
  refine matEq_trans (matEq_symm (matAdd_congr_matEq (transpose_scaleMat _ C p p) (matEq_refl _ p p))) ?_
  exact matEq_trans h (matEq_symm (matEq_trans (scaleMat_eq_mul_left _ _ p p) (matMul_zero_right p p p _)))

#print axioms of_scale

end LeanProofs.IPRA.Analysis.RationalSkew
