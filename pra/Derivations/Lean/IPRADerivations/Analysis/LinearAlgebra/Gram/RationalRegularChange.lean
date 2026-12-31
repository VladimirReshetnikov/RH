import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalInverseTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricPoint

/-! # Local changes between isometric representatives

At every prime, the change of frame is a product of three isometries.
In particular its blocks belong to the regular representation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2} {p E a H U h D K γ t u : PTm n}

theorem change_isometry (hp : Γ ⊢[PRAAx] prime p) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (l : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h D u)
    (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] isometry E a H U h (changeAt L p (U*h) D γ t u) :=
  transport_isometry alg (isometric_at hp alg l) (isometric_at hp alg r) f.andE₁

theorem change_regular (hp : Γ ⊢[PRAAx] prime p) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (l : Γ ⊢[PRAAx] isometricPoint L E a H U h D t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a H U h D u)
    (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] isBlockAlgMat E a U U h (changeAt L p (U*h) D γ t u) :=
  (change_isometry hp alg l r f).andE₁.andE₁

#print axioms change_isometry
#print axioms change_regular

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
