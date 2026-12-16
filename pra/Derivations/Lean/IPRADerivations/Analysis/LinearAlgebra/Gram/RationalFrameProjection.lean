import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftAlignment

/-! # Align two projected frames by lifting their difference -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (matAdd_comm)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matSub_congr_matEq matAdd_sub_cancel)
open RationalMetricPairing (shiftLift)
open private matSub_add_cancel from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X A B Z J m d r N : PTm n}

theorem project_shift (right : Γ ⊢[PRAAx] matEq (matMul P X m d m) (identityMat m) m m)
    (eq : Γ ⊢[PRAAx] matEq (matSub (matMul P A m d N) (matMul P B m d N) m N)
      (matMul Z J m r N) m N) :
    Γ ⊢[PRAAx] matEq (matMul P (shiftLift A (matMul X Z d m r) J d r N) m d N)
      (matMul P B m d N) m N := by
  let U := matMul P A m d N
  let V := matMul P B m d N
  let D := matSub U V m N
  have lift := matEq_trans (matEq_symm (matMul_assoc P X Z m d m r))
    (matEq_trans (matMul_congr_left Z m m r right) (matMul_id_left Z m r))
  have correction := matEq_trans (matEq_symm (matMul_assoc P _ J m d r N))
    (matEq_trans (matMul_congr_left J m r N lift) (matEq_symm eq))
  have sum := matEq_trans (matAdd_comm (Γ := Γ) V D m N) (matAdd_sub_cancel U V m N)
  exact matEq_trans (matMul_sub_right P A _ m d N)
    (matEq_trans (matSub_congr_matEq (matEq_symm sum) correction) (matSub_add_cancel V D m N))

#print axioms project_shift

end LeanProofs.IPRA.Analysis.RationalSplitColumn
