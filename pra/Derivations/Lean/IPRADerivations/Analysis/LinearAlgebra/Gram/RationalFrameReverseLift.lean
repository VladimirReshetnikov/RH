import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorAllowed

/-! # Reversing a pair of lifts negates the level correction -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matAdd_assoc matAdd_congr_matEq)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integer_neg)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (scaleMat_neg)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel matSub_self)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_lift {W G H X Y A M q : PTm n}
    (pair : Γ ⊢[PRAAx] liftedPair W G H X Y A M q) (ny : Γ ⊢[PRAAx] nonzero (determinant Y q))
    (iy : Γ ⊢[PRAAx] integerMatrix Y q) (inv : Γ ⊢[PRAAx] integerMatrix (ratInv Y q) q) :
    Γ ⊢[PRAAx] liftedPair W H G Y X (matNeg A q q) M q := by
  unfold liftedPair at pair
  ipra_rcases pair as ⟨_,_,_,ia,diff,gx,gy⟩
  refine .andI ny (.andI iy (.andI inv (.andI (integer_neg ia) (.andI ?_ (.andI gy gx)))))
  refine matEq_trans (matEq_eq_matNeg_of_matAdd_zero ?_)
    (matEq_trans (matNeg_congr_matEq diff) (matEq_symm (scaleMat_neg (natCode M) A q q)))
  exact matEq_trans (matEq_symm (matAdd_assoc (matSub X Y q q) Y (matNeg X q q) q q))
    (matEq_trans (matAdd_congr_matEq (matAdd_sub_cancel X Y q q) (matEq_refl _ q q)) (matSub_self X q q))

#print axioms reverse_lift

end LeanProofs.IPRA.Analysis.RationalSplitColumn
