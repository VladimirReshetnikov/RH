import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameTransition

/-! # Read the common chart through the original lift matrices -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel

open_ipra
open RationalBlockMatrices (blockDiagMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : FrameModel n}
variable {J C p h d N cap cap' B B' u u' F K coords : PTm n}
variable {G U V P Q W R S b r : PTm n}

theorem resize_difference {b' r' L T : PTm n}
    (cols : Γ ⊢[PRAAx] b ≐ b') (rows : Γ ⊢[PRAAx] r ≐ r')
    (ok : Γ ⊢[PRAAx] differenceIdentity G J U V P Q W K R S L T d b' r' r') :
    Γ ⊢[PRAAx] differenceIdentity G J U V P Q W K R S L T d b r r := by
  ipra_rw [cols,rows] using [subst_differenceIdentity]
  exact ok

theorem comparison (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat J C p h) (p+h)))
    (left : Γ ⊢[PRAAx] z.checksAt B J C p h d u N cap)
    (right : Γ ⊢[PRAAx] (z.changeMotion F coords).checksAt B' J C p h d u' N cap')
    (step : Γ ⊢[PRAAx] matEq (matMul z.motion K d d d) F d d)
    (cols : Γ ⊢[PRAAx] b ≐ p+h)
    (rows : Γ ⊢[PRAAx] r ≐ z.blocks*h+z.blocks*h) :
    let t := z.changeMotion F coords
    let H := blockDiagMat J C p h
    (Γ ⊢[PRAAx] matEq H G b b) →
    (Γ ⊢[PRAAx] U ≐ z.action p h d) → (Γ ⊢[PRAAx] V ≐ t.action p h d) →
    (Γ ⊢[PRAAx] matEq z.metric W d d) →
    (Γ ⊢[PRAAx] matEq (z.projected p h d) P b d) →
    (Γ ⊢[PRAAx] matEq (t.projected p h d) Q b d) →
    (Γ ⊢[PRAAx] matEq (z.constraints p h d) R r d) →
    (Γ ⊢[PRAAx] matEq (t.constraints p h d) S r d) →
    (Γ ⊢[PRAAx] differenceIdentity G H U V P Q W K R S
      (z.firstCorrection t H p h d) (z.secondCorrection t H p h d) d b r r) := by
  intro t H border hu hv metric im₁ im₂ ker₁ ker₂
  have raw := resize_difference cols rows (difference nz left right step)
  exact difference_congr border (matEq_refl _ _ _) (matEq_of_eq hu.eqSymm)
    (matEq_of_eq hv.eqSymm) im₁ im₂ metric (matEq_refl _ _ _) ker₁ ker₂ raw

#print axioms comparison

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameModel
