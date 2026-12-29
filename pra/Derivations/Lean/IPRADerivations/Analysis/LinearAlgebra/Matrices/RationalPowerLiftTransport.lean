import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedTraceTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSphericalTrace

/-! # Transport a coarse power lift to a common space

The inclusion need only intertwine the tested operators. For a marked
mean, it suffices to intertwine the means and transport the mark. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A Z u H B P V L d i C D m A' Z' e X e' X' : PTm n}

theorem transport_powerLift
    (l : Γ ⊢[PRAAx] powerLift A Z u H B P V L d i)
    (dc : Γ ⊢[PRAAx] matEq (matMul D C u m u) (identityMat u) u u)
    (ac : Γ ⊢[PRAAx] matEq (matMul A' C m m u) (matMul C A m u u) m u)
    (mark : Γ ⊢[PRAAx] matEq Z' (transport C Z D m u) m m) :
    Γ ⊢[PRAAx] powerLift A' Z' m H B P (matMul C V m u d) (matMul L D d u m) d i := by
  ipra_obtain ⟨ret,z,act⟩ := l
  unfold transport at mark
  unfold powerLift
  refine .andI ?_ (.andI ?_ ?_)
  · ipra_mat_mul [dc,ret]
  · ipra_mat_mul [mark,z]
  · ipra_mat_mul [ac,act]

theorem transport_marked_powerLift
    (l : Γ ⊢[PRAAx] powerLift A (matMul e X u u u) u H B P V L d i)
    (dc : Γ ⊢[PRAAx] matEq (matMul D C u m u) (identityMat u) u u)
    (ac : Γ ⊢[PRAAx] matEq (matMul A' C m m u) (matMul C A m u u) m u)
    (ec : Γ ⊢[PRAAx] matEq (matMul e' C m m u) (matMul C e m u u) m u)
    (image : Γ ⊢[PRAAx] matEq X' (transport C X D m u) m m) :
    Γ ⊢[PRAAx] powerLift A' (matMul e' X' m m m) m H B P
      (matMul C V m u d) (matMul L D d u m) d i := by
  refine transport_powerLift l dc ac ?_
  unfold transport at image ⊢
  ipra_mat_mul [image,ec]

#print axioms transport_powerLift
#print axioms transport_marked_powerLift

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
