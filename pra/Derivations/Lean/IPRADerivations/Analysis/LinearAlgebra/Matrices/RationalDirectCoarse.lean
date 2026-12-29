import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoarsePowerTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCutSummand
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSummandMaps

/-! # A coarse test from power lifts on the two summands

Use the block inclusion after the coarse inclusion and the block
projection before the coarse retraction. The local test operators
can be chosen separately for each power. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalBlockMatrices (blockDiagMat)
open RationalBlockPartitions (upper lower)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {G₁ A₁ T₁ S₁ e₁ G₂ A₂ T₂ S₂ e₂ c r s X Y N H B P V L u K D Q W R v i : PTm n}

theorem coarseTest_of_direct_sum
    (left : Γ ⊢[PRAAx] cutSystem G₁ A₁ T₁ S₁ e₁ c r)
    (right : Γ ⊢[PRAAx] cutSystem G₂ A₂ T₂ S₂ e₂ c s)
    (cmp : let m := r+s
      Γ ⊢[PRAAx] cutComparison (blockDiagMat G₁ G₂ r s) (blockDiagMat A₁ A₂ r s)
        (blockDiagMat T₁ T₂ r s) (blockDiagMat S₁ S₂ r s) (blockDiagMat e₁ e₂ r s) c
        (transport (inclLeft r s) X (upper r s) m r) (transport (inclRight r s) Y (lower r s) m s) m N)
    (a : Γ ⊢[PRAAx] powerLift A₁ (matMul e₁ X r r r) r H B P V L u i)
    (b : Γ ⊢[PRAAx] powerLift A₂ (matMul e₂ Y s s s) s K D Q W R v i) :
    let m := r+s
    Γ ⊢[PRAAx] coarseTest (blockDiagMat G₁ G₂ r s)
      (blockDiagMat T₁ T₂ r s) (blockDiagMat S₁ S₂ r s) (blockDiagMat e₁ e₂ r s) c
      (transport (inclLeft r s) X (upper r s) m r) (transport (inclRight r s) Y (lower r s) m s) m N
      H B P (matMul (inclLeft r s) V m r u) (matMul L (upper r s) u r m) u
      K D Q (matMul (inclRight r s) W m s v) (matMul R (lower r s) v s m) v i := by
  refine coarseTest_intro cmp ?_ ?_
  · exact powerLift_of_summand cmp.andE₁ left a (upper_inclLeft r s)
      (blockDiag_inclLeft A₁ A₂ r s) (blockDiag_inclLeft T₁ T₂ r s)
      (blockDiag_inclLeft S₁ S₂ r s) (matEq_refl _ _ _)
  · exact powerLift_of_summand cmp.andE₁ right b (lower_inclRight r s)
      (blockDiag_inclRight A₁ A₂ r s) (blockDiag_inclRight T₁ T₂ r s)
      (blockDiag_inclRight S₁ S₂ r s) (matEq_refl _ _ _)

#print axioms coarseTest_of_direct_sum

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
