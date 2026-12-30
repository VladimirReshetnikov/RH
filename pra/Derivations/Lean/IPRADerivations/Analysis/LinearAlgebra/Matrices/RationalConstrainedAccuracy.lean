import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnSquareBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConstrainedLeastSquares

/-! # Entrywise accuracy of constrained least squares

A single feasible column whose error has small squared norm suffices
to bound every error in the computed solution. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19700

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open RationalArgmin (transitive)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra (matEq matMul smallEntries)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricTraceInequalities (energyBound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C D H W m k t B T : PTm n}

theorem constrainedResidual_small (ht : Γ ⊢[PRAAx] le one T)
    (z : Γ ⊢[PRAAx] matEq (matMul D W t k one) (zeroMat t one) t one)
    (e : Γ ⊢[PRAAx] energyBound (matSub H (matMul C W m k one) m one) m B T) :
    Γ ⊢[PRAAx] smallEntries (constrainedResidual C D H m k t one) m one B T :=
  energyBound.smallEntries ht (transitive (constrainedResidual_least C H m z) e)

#print axioms constrainedResidual_small

end LeanProofs.IPRA.Analysis.RationalInnerInverse
