import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingTraceTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeSplitting

/-! # Transfer of a splitting by power traces

Keep the polynomial data fixed. Clearing denominators by a positive
integer preserves the stable projector. Equal power traces after
clearing thus give equal projector traces and preserve properness. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.Analysis.RationalPrimeSplitting

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat)
open RationalBlockKrylov (monic split_block split_idempotent split_commutes)
open RationalCyclicAction (sameTraces)
open RationalIdempotentBasis (proper_of_same_trace)
open RationalMatrixHorner (trace_fitting_of_sameTraces)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalSignedInteger (natCode)
open RationalStableProjector (fitting_nat_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u K K' m h t b : PTm n}

theorem summand_trace_of_sameTraces (hm : Γ ⊢[PRAAx] le one (m*h)) (hb : Γ ⊢[PRAAx] le one b)
    (tr : Γ ⊢[PRAAx] sameTraces
      (scaleMat (natCode b) (monic K (coef t) m h (deg t)) (m*h) (m*h))
      (scaleMat (natCode b) (monic K' (coef t) m h (deg t)) (m*h) (m*h)) (m*h)) :
    Γ ⊢[PRAAx] matTrace (summand K m h t) (m*h) ≐ matTrace (summand K' m h t) (m*h) := by
  have scaled (X : PTm n) := matTrace_congr_matEq
    (fitting_nat_scale (monic X (coef t) m h (deg t)) (m*h) hb)
  exact ipra_chain [← scaled K,trace_fitting_of_sameTraces hm tr,scaled K']

theorem resolved_of_sameTraces (field : Γ ⊢[PRAAx] isRatField E u h)
    (hm : Γ ⊢[PRAAx] le one (m*h)) (hb : Γ ⊢[PRAAx] le one b)
    (out : Γ ⊢[PRAAx] resolved E u K m h t)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K')
    (tr : Γ ⊢[PRAAx] sameTraces
      (scaleMat (natCode b) (monic K (coef t) m h (deg t)) (m*h) (m*h))
      (scaleMat (natCode b) (monic K' (coef t) m h (deg t)) (m*h) (m*h)) (m*h)) :
    Γ ⊢[PRAAx] resolved E u K' m h t := by
  have alg := isRatField_comm field
  ipra_obtain ⟨hc,_,idem,_,proper⟩ := out
  have keep := proper_of_same_trace idem (summand_trace_of_sameTraces hm hb tr) proper
  exact .andI hc (.andI (split_block alg hc mem)
    (.andI (split_idempotent _ _ _ _ _) (.andI (split_commutes alg hc mem) keep)))

#print axioms summand_trace_of_sameTraces
#print axioms resolved_of_sameTraces

end LeanProofs.IPRA.Analysis.RationalPrimeSplitting
