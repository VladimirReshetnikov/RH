import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelDisplacement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # A fixed displacement of a positive definite isometry vanishes

A fixed vector pairs equally with X and its image. When the difference
is a positive multiple of that vector, its quadratic form vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat zeroMat_at matAdd_zero_left matAdd_congr_matEq matMul_zero_right)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_refl)
open RationalLevelBasis (cancel_scale)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_eq_mul_left scaleMat_mul_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_right matSub_self
  matAdd_sub_cancel metricGram)
open RationalOrthogonalBasis (quadForm_zero_iff_vecZero)
open RationalSplitColumn (dual fixed_products)
open RationalSymmetricFactorization (symmetric positivePivots)
open private matEq_zeroMat_of_vecZero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U A M m V X : PTm n}

private theorem scale_zero (s b : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (zeroMat b one) b one) (zeroMat b one) b one :=
  matEq_trans (scaleMat_eq_mul_left _ _ b one) (matMul_zero_right b b one _)

theorem fixed_displacement (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (pos : Γ ⊢[PRAAx] le one M)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G U m m) G m m)
    (fix : Γ ⊢[PRAAx] matEq (matMul U V m m one) V m one)
    (diff : Γ ⊢[PRAAx] matEq (matSub (matMul U X m m one) X m one)
      (scaleMat (natCode M) V m one) m one) :
    Γ ⊢[PRAAx] matEq V (zeroMat m one) m one := by
  let L := dual G V m one
  have orth := matEq_trans (matMul_sub_right L _ X one m one)
    (matEq_trans (matSub_congr_matEq (fixed_products X one iso fix) (matEq_refl _ one one))
      (matSub_self _ one one))
  have gram : Γ ⊢[PRAAx] matEq (metricGram G V m one) (zeroMat one one) one one := by
    refine cancel_scale pos (matEq_trans (matEq_symm (scaleMat_mul_left _ L V one m one)) ?_)
    exact matEq_trans (matMul_congr_right L one m one (matEq_symm diff))
      (matEq_trans orth (matEq_symm (scale_zero _ one)))
  apply matEq_zeroMat_of_vecZero
  apply (quadForm_zero_iff_vecZero G V m sg pg).iffMp
  exact rationalEq_trans (matEq_at gram (le_refl one) (le_refl one))
    (rationalEq_of_eq (zeroMat_at _ _ _ _ (le_refl one) (le_refl one)))

theorem stationary (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (pos : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] levelIsometry G U A M m)
    (e : Γ ⊢[PRAAx] matEq (matMul A (matMul A X m m one) m m one) (zeroMat m one) m one) :
    Γ ⊢[PRAAx] matEq (matMul A X m m one) (zeroMat m one) m one := by
  let V := matMul A X m m one
  have zero := matEq_trans (displacement V h)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) e) (scale_zero _ m))
  refine fixed_displacement sg pg pos h.andE₂.andE₂ ?_ (displacement X h)
  exact matEq_trans (matEq_symm (matAdd_sub_cancel _ V m one))
    (matEq_trans (matAdd_congr_matEq zero (matEq_refl V m one)) (matAdd_zero_left V m one))

#print axioms fixed_displacement
#print axioms stationary

end LeanProofs.IPRA.Analysis.RationalLatticeBox
