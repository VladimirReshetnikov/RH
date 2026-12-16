import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCoordinateTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLeftCancel

/-! # A single adjoint identity supplies both cancellation tests and invariance -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests.Assignment

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrixLaws_of_adjoint {p A B D E : PTm 2} {G q d f u z : PTm n}
    (hq : Γ ⊢[PRAAx] le two q)
    (left : Γ ⊢[PRAAx] transports p A D G q d f u z)
    (right : Γ ⊢[PRAAx] transports p B E G q d f u z)
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z) :
    Γ ⊢[PRAAx] matrixLaws p A B G q d f u z := by
  refine .andI (moves_left_of_adjoint hq left adj) (.andI (moves_right_of_adjoint hq right adj) ?_)
  ipra_enter [hj] with [hq,left,right,adj] using [subst_transports,subst_adjointOn,subst_invariant]
  exact invariant_of_transports (le_trans Common.one_le_two hq) left right adj hj

#print axioms matrixLaws_of_adjoint

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests.Assignment
