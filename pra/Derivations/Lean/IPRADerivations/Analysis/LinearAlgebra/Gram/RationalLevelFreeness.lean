import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelIteration
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelColumns

/-! # A definite integral lattice has trivial principal stabilizer at level M > 2 -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 10600

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U A M m X Y Z k T : PTm n}

open RationalBlockTriangular (matMul_zero_right matAdd_congr_matEq matAdd_zero_right)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat_eq_mul_left scaleMat_congr_matEq)
open RationalOrthogonalBasis (subst_colVec)

theorem increment_kills (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (hm : Γ ⊢[PRAAx] lt two M)
    (h : Γ ⊢[PRAAx] levelIsometry G U A M m) (ix : Γ ⊢[PRAAx] integerRect X m one) :
    Γ ⊢[PRAAx] matEq (matMul A X m m one) (zeroMat m one) m one :=
  descent_end sg pg ig (descent_upto sg pg ig hm h ix (le_refl _) (le_refl _))

theorem increment_zero (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (hm : Γ ⊢[PRAAx] lt two M)
    (h : Γ ⊢[PRAAx] levelIsometry G U A M m) :
    Γ ⊢[PRAAx] matEq A (zeroMat m m) m m := by
  apply vanishes_on_columns
  unfold killsColumns
  ipra_enter [hi] with [sg,pg,ig,hm,h] using [subst_symmetric,subst_positivePivots,
    subst_integerMatrix,subst_levelIsometry,subst_matEq,subst_matMul,subst_colVec,
    subst_identityMat,subst_zeroMat]
  exact increment_kills sg pg ig hm h (identity_column_integral hi)

theorem level_free (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (hm : Γ ⊢[PRAAx] lt two M)
    (h : Γ ⊢[PRAAx] levelIsometry G U A M m) :
    Γ ⊢[PRAAx] matEq U (identityMat m) m m := by
  have nil := increment_zero sg pg ig hm h
  refine matEq_trans h.andE₂.andE₁ (matEq_trans (matAdd_congr_matEq (matEq_refl _ m m) ?_)
    (matAdd_zero_right _ m m))
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) nil)
    (matEq_trans (scaleMat_eq_mul_left _ _ m m) (matMul_zero_right m m m _))

#print axioms increment_kills
#print axioms increment_zero
#print axioms level_free

end LeanProofs.IPRA.Analysis.RationalLatticeBox
