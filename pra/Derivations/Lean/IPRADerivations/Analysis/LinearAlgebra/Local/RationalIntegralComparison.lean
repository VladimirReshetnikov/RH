import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic

/-! # Comparing local matrices by common rational approximations

The approximations may be translated independently by integral
matrices. Equality after translation suffices for integrality of
the original difference. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B X Y Z W G G' m k : PTm n}

theorem cancel_equal_images (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (eq : Γ ⊢[PRAAx] matEq G G' m m)
    (e : Γ ⊢[PRAAx] matEq (matMul G X m m k) (matMul G' Y m m k) m k) :
    Γ ⊢[PRAAx] matEq X Y m k := by
  have a := matEq_matMul (matEq_refl (ratInv G m) m m) e
  have inv := ratInv_mul_left G m nz
  exact matEq_trans (by ipra_mat_mul [inv]) (matEq_trans a (by ipra_mat_mul [matEq_symm eq,inv]))

theorem subtract_shift (hp : Γ ⊢[PRAAx] prime p)
    (near : Γ ⊢[PRAAx] integralRect p (matSub A X m k) m k)
    (hz : Γ ⊢[PRAAx] integralRect p Z m k) :
    Γ ⊢[PRAAx] integralRect p (matSub A (matAdd X Z m k) m k) m k := by
  have e : Γ ⊢[PRAAx] matEq (matSub A (matAdd X Z m k) m k) (matSub (matSub A X m k) Z m k) m k := by
    ipra_mat_expr
  ipra_mat_integral using e

theorem integral_difference (hp : Γ ⊢[PRAAx] prime p)
    (l : Γ ⊢[PRAAx] integralRect p (matSub A X m k) m k)
    (r : Γ ⊢[PRAAx] integralRect p (matSub B Y m k) m k)
    (e : Γ ⊢[PRAAx] matEq X Y m k) :
    Γ ⊢[PRAAx] integralRect p (matSub A B m k) m k := by
  have h : Γ ⊢[PRAAx] matEq (matSub A B m k) (matSub (matSub A X m k) (matSub B Y m k) m k) m k := by
    ipra_mat_expr [e]
  ipra_mat_integral using h

theorem integral_transition_image (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hx : Γ ⊢[PRAAx] integralRect p X m k)
    (diff : Γ ⊢[PRAAx] integralRect p (matSub (matMul (ratInv A m) X m m k)
      (matMul (ratInv B m) X m m k) m k) m k) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul B (ratInv A m) m m m) X m m k) m k := by
  have e : Γ ⊢[PRAAx] matEq (matMul (matMul B (ratInv A m) m m m) X m m k)
      (matAdd (matMul B (matSub (matMul (ratInv A m) X m m k)
        (matMul (ratInv B m) X m m k) m k) m m k) X m k) m k := by
    ipra_mat_expr [ratInv_mul_right B m nz]
  ipra_mat_integral using e

#print axioms cancel_equal_images
#print axioms subtract_shift
#print axioms integral_difference
#print axioms integral_transition_image

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
