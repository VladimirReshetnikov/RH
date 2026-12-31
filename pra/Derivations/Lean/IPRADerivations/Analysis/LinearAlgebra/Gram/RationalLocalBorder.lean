import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryDirectSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportCongruence

/-! # Adjoining identity blocks to a local trace isometry

Direct sums preserve integrality at the chosen prime. The resulting
matrix may be replaced by any well-formed code for the same map. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat integralRect_blockDiagMat)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C U V h X Y : PTm n}

theorem local_isometry_congr (hp : Γ ⊢[PRAAx] prime p)
    (wf : Γ ⊢[PRAAx] wellFormedRect Y (U*h) (U*h))
    (eq : Γ ⊢[PRAAx] matEq X Y (U*h) (U*h))
    (f : Γ ⊢[PRAAx] localIsometry p E a C U h X) :
    Γ ⊢[PRAAx] localIsometry p E a C U h Y :=
  .andI (isometry_congr eq f.andE₁)
    (integralRect_congr_matEq _ _ _ _ _ hp wf (matEq_symm eq) f.andE₂)

theorem local_isometry_identity (U : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) :
    Γ ⊢[PRAAx] localIsometry p E a C U h (identityMat (U*h)) :=
  .andI (identity_isometry (basisTraceGram E C h) U b.andE₂.andE₁.andE₁)
    (integralRect_identityMat _ _ hp)

theorem local_isometry_direct_sum (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] localIsometry p E a C U h X)
    (g : Γ ⊢[PRAAx] localIsometry p E a C V h Y) :
    Γ ⊢[PRAAx] localIsometry p E a C (U+V) h (blockDiagMat X Y (U*h) (V*h)) := by
  refine .andI (isometry_direct_sum f.andE₁ g.andE₁) ?_
  have dim : Γ ⊢[PRAAx] (U+V)*h ≐ U*h+V*h := by ipra_ring
  ipra_rw [dim] using [subst_integralRect,subst_blockDiagMat]
  exact integralRect_blockDiagMat _ _ _ _ _ hp f.andE₂ g.andE₂

theorem local_isometry_border (V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (f : Γ ⊢[PRAAx] localIsometry p E a C U h X) :
    Γ ⊢[PRAAx] localIsometry p E a C (U+V) h
      (blockDiagMat X (identityMat (V*h)) (U*h) (V*h)) :=
  local_isometry_direct_sum hp f (local_isometry_identity V hp b)

#print axioms local_isometry_congr
#print axioms local_isometry_identity
#print axioms local_isometry_direct_sum
#print axioms local_isometry_border

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
