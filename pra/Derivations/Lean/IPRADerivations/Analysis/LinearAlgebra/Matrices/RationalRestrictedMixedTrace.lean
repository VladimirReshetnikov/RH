import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExtensionProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceTactic

/-! # Testing mixed powers on a summand

Compress the ambient test to the summand before taking traces.
Only the second power needs a positive exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open RationalCyclicAction (commutes power)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B L T W m r : PTm n}

theorem commutes_restrict_of_extension
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r)
    (h : Γ ⊢[PRAAx] commutes (extension B L T m r) W m) :
    Γ ⊢[PRAAx] commutes T (restrict B L W m r) r := by
  unfold commutes extension at h
  unfold commutes restrict
  have e := matMul_congr_right L r m r (matMul_congr_left B m m r h)
  refine matEq_trans (matEq_symm ?_) (matEq_trans e ?_) <;> ipra_mat_mul [ret]

theorem trace_mul_extension (B L W X m r : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul W (extension B L X m r) m m m) m ≐
      matTrace (matMul (restrict B L W m r) X r r r) r := by
  unfold extension restrict
  ipra_mat_trace

theorem trace_extension_powers (W A T i k : PTm n)
    (ret : Γ ⊢[PRAAx] matEq (matMul L B r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matTrace (matMul W (matMul (power (extension B L A m r) m i)
      (power (extension B L T m r) m (succ k)) m m m) m m m) m ≐
      matTrace (matMul (restrict B L W m r)
        (matMul (power A r i) (power T r (succ k)) r r r) r r r) r :=
  (matTrace_congr_matEq (matMul_congr_right W m m m (matEq_symm
    (extension_powers A T i k ret)))).eqTrans (trace_mul_extension B L W _ m r)

#print axioms commutes_restrict_of_extension
#print axioms trace_mul_extension
#print axioms trace_extension_powers

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
