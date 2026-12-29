import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedTraceTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Transporting projections along an adjoint retraction

A retraction preserves idempotence. If the maps form an adjoint
pair for symmetric metrics, transport also preserves self-adjointness.
Intertwining in both directions suffices to transfer commutation. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalCyclicAction (commutes)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (selfAdjoint orthProjector adjoint_pair_flip)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H P C D A A' m r : PTm n}

theorem transport_idempotent (p : Γ ⊢[PRAAx] idempotent P r)
    (ret : Γ ⊢[PRAAx] matEq (matMul D C r m r) (identityMat r) r r) :
    Γ ⊢[PRAAx] idempotent (transport C P D m r) m := by
  unfold idempotent at p ⊢
  unfold transport
  ipra_mat_mul [ret,p]

theorem transport_selfAdjoint (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H r)
    (p : Γ ⊢[PRAAx] selfAdjoint H P r)
    (adj : Γ ⊢[PRAAx] matEq (matMul G C m m r) (matMul (transpose D r m) H m r r) m r) :
    Γ ⊢[PRAAx] selfAdjoint G (transport C P D m r) m := by
  unfold selfAdjoint at p ⊢
  unfold transport
  ipra_mat_expr [adj,p,adjoint_pair_flip hs gs adj]

theorem transport_orthProjector (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H r)
    (p : Γ ⊢[PRAAx] orthProjector H P r)
    (ret : Γ ⊢[PRAAx] matEq (matMul D C r m r) (identityMat r) r r)
    (adj : Γ ⊢[PRAAx] matEq (matMul G C m m r) (matMul (transpose D r m) H m r r) m r) :
    Γ ⊢[PRAAx] orthProjector G (transport C P D m r) m :=
  .andI (transport_idempotent p.andE₁ ret) (transport_selfAdjoint gs hs p.andE₂ adj)

theorem transport_commutes (comm : Γ ⊢[PRAAx] commutes A' P r)
    (ac : Γ ⊢[PRAAx] matEq (matMul A C m m r) (matMul C A' m r r) m r)
    (da : Γ ⊢[PRAAx] matEq (matMul D A r m m) (matMul A' D r r m) r m) :
    Γ ⊢[PRAAx] commutes (transport C P D m r) A m := by
  unfold commutes at comm ⊢
  unfold transport
  ipra_mat_mul [ac,comm,da]

#print axioms transport_idempotent
#print axioms transport_selfAdjoint
#print axioms transport_orthProjector
#print axioms transport_commutes

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
