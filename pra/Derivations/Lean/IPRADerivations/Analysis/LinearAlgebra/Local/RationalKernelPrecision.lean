import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # A finite precision test for singularity

An inverse loses at most the number of digits needed to clear its
denominators. One digit beyond that loss detects a primitive kernel
column. The precision is a term even for a singular matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalInversion (clearMatExp subst_clearMatExp)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A B X m r s : PTm n}

/-- Precision needed to recover one digit through the inverse of A. -/
def kernelPrecision (p A m : PTm n) : PTm n := clearMatExp p (ratInv A m) m m + one
ipra_subst kernelPrecision [subst_clearMatExp,subst_ratInv]

/-- A left inverse suffices even for rectangular systems. -/
theorem recover_digits (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] matEq (matMul B A m s m) (identityMat m) m m)
    (high : Γ ⊢[PRAAx] peDivRect p (clearMatExp p B m s + d) (matMul A X s m r) s r) :
    Γ ⊢[PRAAx] peDivRect p d X m r := by
  apply divide_integral hp
  refine of_equal hp (matEq_symm (matMul_inverse_pair_left X r left)) ?_
  refine change_bound ?_ (product hp (clear_bound B m s hp) (bound_of_divisible hp high))
  let e := clearMatExp p B m s
  change Γ ⊢[PRAAx] d + (e + zero) ≐ (zero + (e + d)) + zero
  ipra_ring

theorem singular_of_kernel (hp : Γ ⊢[PRAAx] prime p)
    (live : Γ ⊢[PRAAx] neg (peDivRect p one X m r))
    (high : Γ ⊢[PRAAx] peDivRect p (kernelPrecision p A m) (matMul A X m m r) m r) :
    Γ ⊢[PRAAx] neg (nonzero (determinant A m)) := by
  refine .impI (live.wk.impE (recover_digits one hp.wk (ratInv_mul_left A m .hyp0) ?_))
  exact high.wk

#print axioms subst_kernelPrecision
#print axioms recover_digits
#print axioms singular_of_kernel

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
