import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Valuation bounds for replacing a vector by its projection -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalKroneckerProduct (matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B P D x m k r u v : PTm n} {s : ZT n}

theorem product_zero_right (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A m k s) (b : Γ ⊢[PRAAx] bound p B k r (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] bound p (matMul A B m k r) m r s := by
  refine change_bound ?_ (product hp a b)
  unfold ZT.eq
  ipra_ring

theorem tensor_zero_right (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A u v s) (b : Γ ⊢[PRAAx] bound p B m k (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] bound p (matKron A B u v m k) (u*m) (v*k) s := by
  refine change_bound ?_ (tensor_bound hp a b)
  unfold ZT.eq
  ipra_ring

/-- If Bx is the image of Px under D, only the difference between A and AD
matters for estimating A(P−B)x. No integrality of D is needed. -/
theorem projection_error (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p (matSub A (matMul A D m k k) m k) m k s)
    (b : Γ ⊢[PRAAx] matEq (matMul B x k k r) (matMul D (matMul P x k k r) k k r) k r)
    (w : Γ ⊢[PRAAx] bound p (matMul P x k k r) k r (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] bound p (matMul (matMul A (matSub P B k k) m k k) x m k r) m r s := by
  refine of_equal hp ?_ (product_zero_right hp a w)
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _
    (matEq_trans (matMul_sub_left _ _ _ _ _ _) (matSub_congr_matEq (matEq_refl _ _ _) b))) ?_)
  exact matEq_trans (matMul_sub_right _ _ _ _ _ _)
    (matEq_trans (matSub_congr_matEq (matEq_refl _ _ _) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))
      (matEq_symm (matMul_sub_left _ _ _ _ _ _)))

#print axioms projection_error
#print axioms tensor_zero_right

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
