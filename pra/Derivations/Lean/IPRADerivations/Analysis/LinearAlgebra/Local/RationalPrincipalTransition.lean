import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDoubleCoset

/-! # A principal transition via a common reference frame

The local frames A, B and R need only be invertible over the
rationals. The forward and reverse changes between B and R are
integral. This lets us cancel the reference even at a bad prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt transAt eqAt leftAt)
open RationalPositiveDefiniteInverse (ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B R p s m : PTm n}

theorem quotient_chain (A R : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] matEq (matMul (quotient R B m) (quotient B A m) m m m) (quotient R A m) m m := by
  unfold quotient
  ipra_mat_mul [ratInv_mul_left B m nz]

theorem principal_transition_iff (A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] nonzero (determinant B m)) (r : Γ ⊢[PRAAx] nonzero (determinant R m))
    (toRef : Γ ⊢[PRAAx] integralRect p (quotient R B m) m m)
    (fromRef : Γ ⊢[PRAAx] integralRect p (quotient B R m) m m) :
    Γ ⊢[PRAAx] Fm.iff (modAt p s (quotient R A m) (quotient R B m) m m)
      (modAt p s (quotient B A m) (identityMat m) m m) := by
  refine .iffI ?_ ?_
  · ipra_enter [e] with [hp,b,r,fromRef]
    have prod := leftAt hp fromRef e
    have inv := matEq_trans (quotient_chain B B r) (ratInv_mul_right B m b)
    exact transAt hp (eqAt hp (matEq_symm (quotient_chain A B r))) (transAt hp prod (eqAt hp inv))
  ipra_enter [e] with [hp,b,toRef]
  have prod := leftAt hp toRef e
  exact transAt hp (eqAt hp (matEq_symm (quotient_chain A R b)))
    (transAt hp prod (eqAt hp (matMul_id_right (quotient R B m) m m)))

#print axioms quotient_chain
#print axioms principal_transition_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
