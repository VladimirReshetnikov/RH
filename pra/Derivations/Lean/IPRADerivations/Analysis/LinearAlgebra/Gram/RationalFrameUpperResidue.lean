import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphSubtract

/-! # Cancelling the common offset in two frame coordinates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (matAdd_congr_matEq matAdd_zero_right matNeg)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_self)
open RationalMetricGraph (sub_pair)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R S U X Y p r : PTm n}

theorem common_offset (l : Γ ⊢[PRAAx] matEq (matSub R U p r) X p r)
    (right : Γ ⊢[PRAAx] matEq (matSub S U p r) Y p r) :
    Γ ⊢[PRAAx] matEq (matSub R S p r) (matSub X Y p r) p r := by
  let V := matNeg U p r
  refine matEq_trans (matEq_symm ?_) (matSub_congr_matEq l right)
  exact matEq_trans (sub_pair R V S V p r)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ p r) (matSub_self V p r))
      (matAdd_zero_right _ p r))

#print axioms common_offset

end LeanProofs.IPRA.Analysis.RationalSplitColumn
