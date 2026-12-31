import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralComparison

/-! # Local images of approximations to inverse columns

If `v` agrees with `A⁻¹ X` modulo integral matrices, then `D A v`
agrees with `D X` modulo integral matrices. The inverse of `A` need
only exist over the rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_approx_image (p A D X v m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (idet : Γ ⊢[PRAAx] nonzero (determinant A m))
    (iD : Γ ⊢[PRAAx] integralRect p D m m)
    (iX : Γ ⊢[PRAAx] integralRect p X m k)
    (near : Γ ⊢[PRAAx] integralRect p (matSub (matMul (ratInv A m) X m m k) v m k) m k) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul D A m m m) v m m k) m k := by
  have e : Γ ⊢[PRAAx] matEq (matMul (matMul D A m m m) v m m k)
      (matMul D (matSub X (matMul A (matSub (matMul (ratInv A m) X m m k) v m k) m m k)
        m k) m m k) m k := by
    ipra_mat_expr [ratInv_mul_right A m idet]
  ipra_mat_integral using e

theorem integral_of_local_gram (p G A D X v m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (idet : Γ ⊢[PRAAx] nonzero (determinant A m))
    (iD : Γ ⊢[PRAAx] integralRect p D m m)
    (iX : Γ ⊢[PRAAx] integralRect p X m k)
    (near : Γ ⊢[PRAAx] integralRect p (matSub (matMul (ratInv A m) X m m k) v m k) m k)
    (wf : Γ ⊢[PRAAx] wellFormedRect G m m)
    (eq : Γ ⊢[PRAAx] matEq G (matMul D A m m m) m m) :
    Γ ⊢[PRAAx] integralRect p G m m ⋏ integralRect p (matMul G v m m k) m k := by
  refine .andI (by ipra_mat_integral using eq) ?_
  have image := integral_approx_image p A D X v m k hp ia idet iD iX near
  ipra_mat_integral using matMul_congr_left v m m k eq

#print axioms integral_approx_image
#print axioms integral_of_local_gram

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
