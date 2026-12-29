import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerLiftTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftTransport

/-! # Including one cut summand in a comparison of two marked actions

The inclusion C takes the entire local cut space into a common space.
V and L operate between the coarse coordinates and that local summand.
The composite maps C V and L D suffice for the marked power test even
when the other summand has a different coarse dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {G A T S e X c u G' A' T' S' e' X' m H B P V L d i C D : PTm n}

theorem powerLift_of_summand
    (outer : Γ ⊢[PRAAx] cutSystem G' A' T' S' e' c m)
    (inner : Γ ⊢[PRAAx] cutSystem G A T S e c u)
    (l : Γ ⊢[PRAAx] powerLift A (matMul e X u u u) u H B P V L d i)
    (dc : Γ ⊢[PRAAx] matEq (matMul D C u m u) (identityMat u) u u)
    (ac : Γ ⊢[PRAAx] matEq (matMul A' C m m u) (matMul C A m u u) m u)
    (tc : Γ ⊢[PRAAx] matEq (matMul T' C m m u) (matMul C T m u u) m u)
    (sc : Γ ⊢[PRAAx] matEq (matMul S' C m m u) (matMul C S m u u) m u)
    (image : Γ ⊢[PRAAx] matEq X' (transport C X D m u) m m) :
    Γ ⊢[PRAAx] powerLift A' (matMul e' X' m m m) m H B P
      (matMul C V m u d) (matMul L D d u m) d i :=
  transport_marked_powerLift l dc ac (intertwine_cut_mean outer inner tc sc) image

#print axioms powerLift_of_summand

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
