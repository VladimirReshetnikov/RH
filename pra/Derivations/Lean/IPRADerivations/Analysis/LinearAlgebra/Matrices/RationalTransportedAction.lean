import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTransportedProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace

/-! # Transporting a commuting projector along a split inclusion

It suffices that A commute with the ambient summand CD and that
the compression DAC commute with the original projector P.
The same inclusion and retraction work for every power of A. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalCyclicAction (commutes power)
open RationalInvariantSubspace (restrict intertwine)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {C D P A T m r : PTm n}

theorem restrict_inclusion
    (ret : Γ ⊢[PRAAx] matEq (matMul D C r m r) (identityMat r) r r)
    (ca : Γ ⊢[PRAAx] commutes (matMul C D m r m) A m) :
    Γ ⊢[PRAAx] matEq (matMul A C m m r) (matMul C (restrict C D A m r) m r r) m r :=
  matEq_symm (intertwine (matEq_refl _ _ _) (matMul_inverse_pair_right C m ret) ca)

theorem restrict_retraction
    (ret : Γ ⊢[PRAAx] matEq (matMul D C r m r) (identityMat r) r r)
    (ca : Γ ⊢[PRAAx] commutes (matMul C D m r m) A m) :
    Γ ⊢[PRAAx] matEq (matMul D A r m m) (matMul (restrict C D A m r) D r r m) r m := by
  unfold restrict
  unfold commutes at ca
  ipra_mat_mul [matEq_symm ca,ret]

theorem transport_commutes_of_restrict
    (ret : Γ ⊢[PRAAx] matEq (matMul D C r m r) (identityMat r) r r)
    (ca : Γ ⊢[PRAAx] commutes (matMul C D m r m) A m)
    (cp : Γ ⊢[PRAAx] commutes (restrict C D A m r) P r) :
    Γ ⊢[PRAAx] commutes (transport C P D m r) A m :=
  transport_commutes cp (restrict_inclusion ret ca) (restrict_retraction ret ca)

theorem mixedOperator_of_intertwining {A' T' : PTm n} (i j : PTm n)
    (ret : Γ ⊢[PRAAx] matEq (matMul D C r m r) (identityMat r) r r)
    (ac : Γ ⊢[PRAAx] matEq (matMul A C m m r) (matMul C A' m r r) m r)
    (tc : Γ ⊢[PRAAx] matEq (matMul T C m m r) (matMul C T' m r r) m r) :
    Γ ⊢[PRAAx] matEq (mixedOperator A T C D m r i j)
      (matMul (power A' r i) (power T' r j) r r r) r r := by
  unfold mixedOperator
  ipra_mat_mul [RationalCyclicAction.power_intertwine j tc,
    RationalCyclicAction.power_intertwine i ac,ret]

#print axioms restrict_inclusion
#print axioms restrict_retraction
#print axioms transport_commutes_of_restrict
#print axioms mixedOperator_of_intertwining

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
