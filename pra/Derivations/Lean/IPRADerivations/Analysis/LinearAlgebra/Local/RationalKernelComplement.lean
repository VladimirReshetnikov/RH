import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Integral projection onto a split kernel

If B H = I, then I − H B kills H and projects onto the kernel of B.
The construction preserves integrality without any denominator bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelComplement

open_ipra
open RationalBlockTriangular (matMul_zero_pair_right matAdd zeroMat)
open RationalIntegralBlocks (integerRect integer_identity integer_mul integer_add integer_neg)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left matMul_sub_right
  matSub_congr_matEq matSub_self matSub_zero_right matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H B m q : PTm n}

def complement (H B m q : PTm n) := matSub (identityMat m) (matMul H B m q m) m m

ipra_subst complement [subst_matSub,subst_identityMat,subst_matMul]

theorem integral (ib : Γ ⊢[PRAAx] integerRect B q m) (ih : Γ ⊢[PRAAx] integerRect H m q) :
    Γ ⊢[PRAAx] integerRect (complement H B m q) m m :=
  integer_add (integer_identity m) (integer_neg (integer_mul ih ib))

theorem sum (H B m q : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (complement H B m q) (matMul H B m q m) m m) (identityMat m) m m :=
  matAdd_sub_cancel _ _ m m

theorem kill_left (bh : Γ ⊢[PRAAx] matEq (matMul B H q m q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul B (complement H B m q) q m m) (zeroMat q m) q m := by
  refine matEq_trans (matMul_sub_right B _ _ q m m) ?_
  refine matEq_trans (matSub_congr_matEq (matMul_id_right B q m) ?_) (matSub_self B q m)
  exact matMul_inverse_pair_left B m bh

theorem kill_right (bh : Γ ⊢[PRAAx] matEq (matMul B H q m q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul (complement H B m q) H m m q) (zeroMat m q) m q := by
  refine matEq_trans (matMul_sub_left _ _ H m m q) ?_
  refine matEq_trans (matSub_congr_matEq (matMul_id_left H m q) ?_) (matSub_self H m q)
  exact matMul_inverse_pair_right H m bh

theorem fixes_kernel (H : PTm n) {X k : PTm n}
    (bx : Γ ⊢[PRAAx] matEq (matMul B X q m k) (zeroMat q k) q k) :
    Γ ⊢[PRAAx] matEq (matMul (complement H B m q) X m m k) X m k := by
  refine matEq_trans (matMul_sub_left _ _ X m m k) ?_
  refine matEq_trans (matSub_congr_matEq (matMul_id_left X m k) ?_) (matSub_zero_right X m k)
  exact matMul_zero_pair_right H m bx

theorem idem (bh : Γ ⊢[PRAAx] matEq (matMul B H q m q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul (complement H B m q) (complement H B m q) m m m)
      (complement H B m q) m m :=
  fixes_kernel H (kill_left bh)

#print axioms integral
#print axioms sum
#print axioms kill_left
#print axioms kill_right
#print axioms idem

end LeanProofs.IPRA.Analysis.RationalKernelComplement
