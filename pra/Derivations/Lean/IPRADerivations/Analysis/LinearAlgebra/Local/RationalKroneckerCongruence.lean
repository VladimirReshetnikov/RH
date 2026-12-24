import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTensorValuation

/-! # Kronecker products modulo a prime power

Change one factor at a time. At each step only the unchanged
factor needs to be integral at the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalKroneckerProduct (matKron matKron_sub_left matKron_sub_right)
open RationalMatrixAlgebra (integralRect matEq_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B C D m r u v : PTm n}

theorem tensor_integral_right {s : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] bound p A m r s) (c : Γ ⊢[PRAAx] integralRect p C u v) :
    Γ ⊢[PRAAx] bound p (matKron A C m r u v) (m*u) (r*v) s := by
  refine change_bound ?_ (tensor_bound hp a (of_integral hp c))
  unfold ZT.eq
  ipra_ring

theorem kronLeftAt (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralRect p A m r)
    (cd : Γ ⊢[PRAAx] modAt p k C D u v) :
    Γ ⊢[PRAAx] modAt p k (matKron A C m r u v) (matKron A D m r u v) (m*u) (r*v) :=
  of_equal hp (matEq_symm (matKron_sub_right _ _ _ _ _ _ _)) (tensor_integral_left hp a cd)

theorem kronRightAt (hp : Γ ⊢[PRAAx] prime p) (ab : Γ ⊢[PRAAx] modAt p k A B m r)
    (c : Γ ⊢[PRAAx] integralRect p C u v) :
    Γ ⊢[PRAAx] modAt p k (matKron A C m r u v) (matKron B C m r u v) (m*u) (r*v) :=
  of_equal hp (matEq_symm (matKron_sub_left _ _ _ _ _ _ _)) (tensor_integral_right hp ab c)

theorem kronAt (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] modAt p k A B m r) (cd : Γ ⊢[PRAAx] modAt p k C D u v)
    (b : Γ ⊢[PRAAx] integralRect p B m r) (c : Γ ⊢[PRAAx] integralRect p C u v) :
    Γ ⊢[PRAAx] modAt p k (matKron A C m r u v) (matKron B D m r u v) (m*u) (r*v) :=
  transAt hp (kronRightAt hp ab c) (kronLeftAt hp b cd)

#print axioms tensor_integral_right
#print axioms kronLeftAt
#print axioms kronRightAt
#print axioms kronAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
