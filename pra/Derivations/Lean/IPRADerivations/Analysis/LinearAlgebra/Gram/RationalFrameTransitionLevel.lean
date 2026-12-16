import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelDifference

/-! # Congruence of a transition between two level transformations -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalMetricPairing (difference_of_common_reduction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W U V A B M q L : PTm n}

theorem level_difference (l : Γ ⊢[PRAAx] special W U A M q) (r : Γ ⊢[PRAAx] special W V B M q) :
    Γ ⊢[PRAAx] matEq (matSub U V q q) (scaleMat (natCode M) (matSub A B q q) q q) q q :=
  matEq_symm (difference_of_common_reduction V U (identityMat q) B A q M r.andE₂.andE₁ l.andE₂.andE₁)

theorem level_cancel (X Y Z : PTm n)
    (l : Γ ⊢[PRAAx] matEq (matMul L X q q q) (identityMat q) q q)
    (e : Γ ⊢[PRAAx] matEq (matSub Y X q q) (scaleMat (natCode M) Z q q) q q) :
    Γ ⊢[PRAAx] matEq (matMul L Y q q q)
      (matAdd (identityMat q) (scaleMat (natCode M) (matMul L Z q q q) q q) q q) q q := by
  have sum := matEq_trans (matEq_symm (matAdd_sub_cancel Y X q q))
    (matEq_trans (matAdd_comm _ X q q) (matAdd_congr_matEq (matEq_refl X q q) e))
  exact matEq_trans (matMul_congr_right L q q q sum)
    (matEq_trans (matMul_add_right L X _ q q q) (matAdd_congr_matEq l (scaleMat_mul_left _ L Z q q q)))

#print axioms level_difference
#print axioms level_cancel

end LeanProofs.IPRA.Analysis.RationalSplitColumn
