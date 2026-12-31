import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Local changes of basis after clearing a denominator

The inverse of A/M is M times the inverse of A. When both changes
are locally integral they preserve integrality of every column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalQuotient

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_scale (A M m : PTm n) (pos : Γ ⊢[PRAAx] le one M)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] matEq (matMul (quotient M A m) (scaleMat (natCode M) (ratInv A m) m m) m m m)
      (identityMat m) m m ⋏
      matEq (matMul (scaleMat (natCode M) (ratInv A m) m m) (quotient M A m) m m m)
        (identityMat m) m m := by
  have clear := recover M A m pos
  refine .andI ?_ ?_
  · exact ipra_chain matEq_trans [scaleMat_mul_left _ _ _ _ _ _,
      matEq_symm (scaleMat_mul_right _ _ _ _ _ _), matMul_congr_left _ _ _ _ clear,
      ratInv_mul_right A m nz]
  · exact ipra_chain matEq_trans [scaleMat_mul_right _ _ _ _ _ _,
      matEq_symm (scaleMat_mul_left _ _ _ _ _ _), matMul_congr_right _ _ _ _ clear,
      ratInv_mul_left A m nz]

theorem integral_change_iff {A B m p : PTm n} (X k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul B A m m m) (identityMat m) m m)
    (wf : Γ ⊢[PRAAx] wellFormedRect X m k) :
    Γ ⊢[PRAAx] Fm.iff (integralRect p (matMul A X m m k) m k) (integralRect p X m k) := by
  refine .iffI ?_ (.impI (integralRect_matMul _ _ _ _ _ _ hp.wk ia.wk .hyp0))
  ipra_enter [ax] with [hp,ib,inv,wf]
  exact integralRect_congr_matEq _ _ _ _ _ hp wf (matEq_symm (matMul_inverse_pair_left X k inv))
    (integralRect_matMul _ _ _ _ _ _ hp ib ax)

#print axioms inverse_scale
#print axioms integral_change_iff

end LeanProofs.IPRA.Analysis.RationalLocalQuotient
