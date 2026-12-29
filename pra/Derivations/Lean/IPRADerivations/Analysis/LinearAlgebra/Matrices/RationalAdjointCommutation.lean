import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorComparison

/-! # Commutation with the backward action

A self-adjoint operator commuting with T also commutes with its
scaled adjoint S. This applies to both the test operator and the
mark, without any nonvanishing assumption on the scale. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalCyclicAction (commutes flip)
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U A T S P δ m e c : PTm n}

namespace RationalMetricTraceInequalities

open RationalKernelProduct (cancel_left)
open RationalMatrixTranspose (transpose_congr_matEq)

theorem commutes_scaledAdjoint
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hu : Γ ⊢[PRAAx] selfAdjoint G U m) (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (h : Γ ⊢[PRAAx] commutes U T m) :
    Γ ⊢[PRAAx] commutes U S m := by
  unfold commutes at h ⊢
  unfold selfAdjoint at hu
  unfold scaledAdjoint at adj
  apply cancel_left (symmetric_positive_nonzero G m gs gp)
  ipra_mat_expr [hu,adj,transpose_congr_matEq h]

#print axioms commutes_scaledAdjoint

end RationalMetricTraceInequalities

namespace RationalEqualizerTrace

open RationalBlockTriangular (matAdd)
open RationalDivision (positive)
open RationalIndependentColumns (idempotent)
open RationalMatrixScaling (scaleMat)
open RationalMetricTraceInequalities (selfAdjoint scaledAdjoint commutes_scaledAdjoint)

theorem cutMark_of_adjoint
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hp : Γ ⊢[PRAAx] idempotent P m) (hu : Γ ⊢[PRAAx] selfAdjoint G P m)
    (pa : Γ ⊢[PRAAx] commutes P A m) (pt : Γ ⊢[PRAAx] commutes P T m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m) :
    Γ ⊢[PRAAx] cutMark A T S P m :=
  ipra_and [hp,pa,pt,commutes_scaledAdjoint gs gp hu adj pt]

theorem cutSystem_of_adjoint
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m) (ta : Γ ⊢[PRAAx] commutes T A m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (hc : Γ ⊢[PRAAx] positive c) (he : Γ ⊢[PRAAx] idempotent e m)
    (ts : Γ ⊢[PRAAx] matEq (matMul T S m m m) (matAdd (identityMat m) (scaleMat c e m m) m m) m m) :
    Γ ⊢[PRAAx] cutSystem G A T S e c m := by
  have sa := flip (commutes_scaledAdjoint gs gp ha adj (flip ta))
  exact ipra_and [gs,gp,ha,ta,sa,hc,he,ts]

#print axioms cutMark_of_adjoint
#print axioms cutSystem_of_adjoint

end RationalEqualizerTrace

end LeanProofs.IPRA.Analysis
