import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence

/-! # Products and inverses at principal level -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s A B m r : PTm n}

theorem principal_right (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A r m)
    (cb : Γ ⊢[PRAAx] modAt p s B (identityMat m) m m) :
    Γ ⊢[PRAAx] modAt p s (matMul A B r m m) A r m :=
  transAt hp (leftAt hp ia cb) (eqAt hp (matMul_id_right A r m))

theorem principal_product (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (ca : Γ ⊢[PRAAx] modAt p s A (identityMat m) m m)
    (cb : Γ ⊢[PRAAx] modAt p s B (identityMat m) m m) :
    Γ ⊢[PRAAx] modAt p s (matMul A B m m m) (identityMat m) m m :=
  transAt hp (principal_right hp ia cb) ca

theorem principal_inverse (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B m m m) (identityMat m) m m)
    (cb : Γ ⊢[PRAAx] modAt p s B (identityMat m) m m) :
    Γ ⊢[PRAAx] modAt p s A (identityMat m) m m :=
  transAt hp (symmAt hp (principal_right hp ia cb)) (eqAt hp ab)

#print axioms principal_right
#print axioms principal_product
#print axioms principal_inverse

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
