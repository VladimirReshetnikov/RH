import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionLevel

/-! # Changing one lift by a transformation at the given level -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalInversion (scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalMetricPairing (difference_of_common_reduction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem left_level_difference {W L X Y D A M q : PTm n} (l : Γ ⊢[PRAAx] special W L D M q)
    (e : Γ ⊢[PRAAx] matEq (matSub Y X q q) (scaleMat (natCode M) A q q) q q) :
    Γ ⊢[PRAAx] matEq (matSub Y (matMul L X q q q) q q)
      (scaleMat (natCode M) (matSub A (matMul D X q q q) q q) q q) q q := by
  refine matEq_symm (difference_of_common_reduction _ Y X _ A q M ?_ ?_)
  · exact matEq_trans (matMul_congr_left X q q q l.andE₂.andE₁)
      (matEq_trans (matMul_add_left _ _ X q q q)
        (matAdd_congr_matEq (matMul_id_left X q q) (scaleMat_mul_right _ D X q q q)))
  exact matEq_trans (matEq_symm (matAdd_sub_cancel Y X q q))
    (matEq_trans (matAdd_comm _ X q q) (matAdd_congr_matEq (matEq_refl X q q) e))

#print axioms left_level_difference

end LeanProofs.IPRA.Analysis.RationalSplitColumn
