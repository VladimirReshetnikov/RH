import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFractionalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # A finite tolerance for exact annihilation

Set the tolerance before choosing the approximating matrix G. If
G kills Z, the error times Z represents the fixed rational product
D Z, whose own denominator bound separates nonzero entries from
zero. No bound on the denominators of G is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra


open RationalBlockTriangular (zeroMat)
open RationalEntryHeight (height subst_height)
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matSub_congr_matEq matSub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D G Z r b m T : PTm n}

def annihilationScale (D Z r b m : PTm n) :=
  succ ((b*(one*height Z b m))*succ (matMul D Z r b m))

ipra_subst annihilationScale [subst_height,subst_matMul]

theorem error_product (D : PTm n)
    (hz : Γ ⊢[PRAAx] matEq (matMul G Z r b m) (zeroMat r m) r m) :
    Γ ⊢[PRAAx] matEq (matMul (matSub D G r b) Z r b m) (matMul D Z r b m) r m :=
  ipra_chain matEq_trans [matMul_sub_left _ _ _ _ _ _,
    matSub_congr_matEq (matEq_refl _ _ _) hz,matSub_zero_right _ _ _]

theorem annihilate_of_small_error
    (hz : Γ ⊢[PRAAx] matEq (matMul G Z r b m) (zeroMat r m) r m)
    (ht : Γ ⊢[PRAAx] le (annihilationScale D Z r b m) T)
    (he : Γ ⊢[PRAAx] smallEntries (matSub D G r b) r b one T) :
    Γ ⊢[PRAAx] matEq (matMul D Z r b m) (zeroMat r m) r m := by
  have pos := le_trans (Common.one_le_succ _) ht
  have cap := smallEntries_mul pos he (smallEntries_height Z b m)
  exact matEq_zero_of_smallEntries ht (smallEntries_congr (error_product D hz) cap)

theorem annihilate_at_scale
    (hz : Γ ⊢[PRAAx] matEq (matMul G Z r b m) (zeroMat r m) r m)
    (he : Γ ⊢[PRAAx] smallEntries (matSub D G r b) r b one (annihilationScale D Z r b m)) :
    Γ ⊢[PRAAx] matEq (matMul D Z r b m) (zeroMat r m) r m :=
  annihilate_of_small_error hz (le_refl _) he

#print axioms error_product
#print axioms annihilate_of_small_error
#print axioms annihilate_at_scale

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
