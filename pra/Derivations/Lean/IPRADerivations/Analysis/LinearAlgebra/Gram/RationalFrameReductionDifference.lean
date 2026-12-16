import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelDifference

/-! # Comparing rectangular representatives of the same matrix at a common level -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_congr_matEq matNeg)
open RationalLocalExceptional (scaleMat_add scaleMat_neg)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalMetricPairing (matSub_common_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reduction_difference {F G R S A B M q t : PTm n}
    (x : Γ ⊢[PRAAx] matEq F (matAdd R (scaleMat (natCode M) A q t) q t) q t)
    (y : Γ ⊢[PRAAx] matEq G (matAdd S (scaleMat (natCode M) B q t) q t) q t)
    (e : Γ ⊢[PRAAx] matEq F G q t) :
    Γ ⊢[PRAAx] matEq (matSub S R q t) (scaleMat (natCode M) (matSub A B q t) q t) q t := by
  let s := natCode M
  let T := scaleMat s B q t
  have sum := matEq_trans (matAdd_comm T S q t) (matEq_trans (matEq_symm (matEq_trans e y)) x)
  refine matEq_trans (matEq_symm (matSub_common_left T S R q t))
    (matEq_trans (matSub_congr_matEq sum (matAdd_comm T R q t)) ?_)
  refine matEq_trans (matSub_common_left R _ T q t) (matEq_symm ?_)
  exact matEq_trans (scaleMat_add s A (matNeg B q t) q t)
    (matAdd_congr_matEq (matEq_refl _ q t) (scaleMat_neg s B q t))

#print axioms reduction_difference

end LeanProofs.IPRA.Analysis.RationalSplitColumn
