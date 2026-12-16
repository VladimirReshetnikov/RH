import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelDifference

/-! # Images of differences under a factored projection -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectedDifference

open_ipra
open RationalBlockTriangular (zeroMat matNeg matAdd_comm)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matSub_congr_matEq matSub_self)
open RationalMetricPairing (matSub_common_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P T Q A B C X Y D b m d N : PTm n}

theorem vanishes (factor : Γ ⊢[PRAAx] matEq (matMul P T b m d) Q b d)
    (read : Γ ⊢[PRAAx] matEq X (matMul T (matSub A B d N) m d N) m N)
    (proj : Γ ⊢[PRAAx] matEq (matMul Q A b d N) (matMul Q B b d N) b N) :
    Γ ⊢[PRAAx] matEq (matMul P X b m N) (zeroMat b N) b N := by
  refine matEq_trans (matMul_congr_right P b m N read)
    (matEq_trans (matEq_symm (matMul_assoc P T _ b m d N)) ?_)
  refine matEq_trans (matMul_congr_left _ b d N factor) (matEq_trans (matMul_sub_right Q A B b d N) ?_)
  exact matEq_trans (matSub_congr_matEq proj (matEq_refl _ b N)) (matSub_self _ b N)

theorem cancel (A B C d N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matSub A B d N) (matSub C B d N) d N) (matSub A C d N) d N :=
  matEq_trans (matSub_congr_matEq (matAdd_comm A _ d N) (matAdd_comm C _ d N))
    (matSub_common_left (matNeg B d N) A C d N)

theorem pair (ex : Γ ⊢[PRAAx] matEq X (matMul T (matSub A B d N) m d N) m N)
    (ey : Γ ⊢[PRAAx] matEq Y (matMul T (matSub C B d N) m d N) m N)
    (eq : Γ ⊢[PRAAx] matEq (matSub X Y m N) D m N) :
    Γ ⊢[PRAAx] matEq (matMul T (matSub A C d N) m d N) D m N := by
  refine matEq_trans (matMul_congr_right T m d N (matEq_symm (cancel A B C d N))) ?_
  exact matEq_trans (matMul_sub_right T _ _ m d N)
    (matEq_trans (matEq_symm (matSub_congr_matEq ex ey)) eq)

#print axioms vanishes
#print axioms pair

end LeanProofs.IPRA.Analysis.RationalProjectedDifference
