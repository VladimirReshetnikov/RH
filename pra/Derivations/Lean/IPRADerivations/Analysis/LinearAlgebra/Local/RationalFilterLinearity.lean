import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSeparabilityFilter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Linearity of the separability filter

Every prefix preserves zero, sums and rational scalar multiples.
The two coefficient matrices are arbitrary. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filtered_zero_input (E d A B j : PTm n) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (zeroMat d d) j) (zeroMat d d) d d := by
  ipra_binduct j using [subst_matEq,subst_filtered,subst_zeroMat]
  · exact matEq_of_eq (filtered_zero _ _ _ _ _)
  · ipra_step [ih] using [subst_matEq,subst_filtered,subst_zeroMat]
    ipra_rw [filtered_succ] using [subst_matEq]
    refine matEq_trans (matAdd_congr_matEq ih (matEq_refl _ _ _)) ?_
    unfold sandwich
    ipra_mat_expr

theorem filtered_add (E d A B P Q j : PTm n) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (matAdd P Q d d) j)
      (matAdd (filtered E d A B P j) (filtered E d A B Q j) d d) d d := by
  ipra_binduct j using [subst_matEq,subst_filtered,subst_matAdd]
  · ipra_rw* [filtered_zero] using [subst_matEq,subst_matAdd]
    ipra_mat_expr
  · ipra_step [ih] using [subst_matEq,subst_filtered,subst_matAdd]
    ipra_rw* [filtered_succ] using [subst_matEq,subst_matAdd]
    refine matEq_trans (matAdd_congr_matEq ih (matEq_refl _ _ _)) ?_
    unfold sandwich
    ipra_mat_expr

theorem filtered_scale (E d A B c P j : PTm n) :
    Γ ⊢[PRAAx] matEq (filtered E d A B (scaleMat c P d d) j)
      (scaleMat c (filtered E d A B P j) d d) d d := by
  ipra_binduct j using [subst_matEq,subst_filtered,subst_scaleMat]
  · ipra_rw* [filtered_zero] using [subst_matEq,subst_scaleMat]
    ipra_mat_expr
  · ipra_step [ih] using [subst_matEq,subst_filtered,subst_scaleMat]
    ipra_rw* [filtered_succ] using [subst_matEq,subst_scaleMat]
    refine matEq_trans (matAdd_congr_matEq ih (matEq_refl _ _ _)) ?_
    unfold sandwich
    ipra_mat_expr

#print axioms filtered_zero_input
#print axioms filtered_add
#print axioms filtered_scale

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
