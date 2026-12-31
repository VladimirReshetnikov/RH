import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowStabilizer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient

/-! # Conjugation of row stabilizers

If F Z = A F and Z X = I, then F (Z Y X) = A (F Y) X.
Only A and X need to be integral to carry the congruence F Y ≡ F
through this identity. In particular, a commuting local unit acts
on the stabilizer by conjugation. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (commute_inverse)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s F r m X Y Z A : PTm n}

theorem fixesRows_conjugate_of_intertwiner (hp : Γ ⊢[PRAAx] prime p)
    (zx : Γ ⊢[PRAAx] matEq (matMul Z X m m m) (identityMat m) m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (ia : Γ ⊢[PRAAx] integralRect p A r r)
    (e : Γ ⊢[PRAAx] matEq (matMul F Z r m m) (matMul A F r r m) r m)
    (f : Γ ⊢[PRAAx] fixesRows p s F r Y m) :
    Γ ⊢[PRAAx] fixesRows p s F r (matMul (matMul Z Y m m m) X m m m) m := by
  unfold fixesRows at f ⊢
  refine congrAt hp (rightAt hp (leftAt hp ia f) ix) ?_ ?_
  · ipra_mat_mul [e]
  · ipra_mat_mul [matEq_symm e,zx]

theorem fixesRows_conjugate (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant X m))
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iz : Γ ⊢[PRAAx] integralRect p (ratInv X m) m m)
    (e : Γ ⊢[PRAAx] matEq (matMul F X m m m) (matMul X F m m m) m m)
    (f : Γ ⊢[PRAAx] fixesRows p s F m Y m) :
    Γ ⊢[PRAAx] fixesRows p s F m (matMul (matMul (ratInv X m) Y m m m) X m m m) m := by
  have zx := ratInv_mul_left X m nz
  exact fixesRows_conjugate_of_intertwiner hp zx ix iz
    (commute_inverse (W := F) e (ratInv_mul_right X m nz) zx) f

#print axioms fixesRows_conjugate_of_intertwiner
#print axioms fixesRows_conjugate

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
