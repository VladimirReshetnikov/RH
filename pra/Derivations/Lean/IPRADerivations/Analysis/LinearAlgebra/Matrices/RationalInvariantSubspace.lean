import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedMetric

/-! # Restrict a matrix action to an invariant subspace

The inclusion B and coordinate map L give a projector E = B L.
For operators commuting with E, multiplication passes to the
coordinate matrices. The induced metric is preserved even when
the projector itself is not orthogonal. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra
open RationalMatrixAlgebra
open RationalCyclicAction (commutes subst_commutes)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIndependentColumns (gram_product translate_gram)
open private metricGram_congr_matEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {E B L G U V W m r : PTm n}

def restrict (B L U m r : PTm n) := matMul L (matMul U B m m r) r m r

ipra_subst restrict

theorem intertwine
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (comm : Γ ⊢[PRAAx] commutes E U m) :
    Γ ⊢[PRAAx] matEq (matMul B (restrict B L U m r) m r r) (matMul U B m m r) m r := by
  refine matEq_trans (matEq_symm (matMul_assoc B L _ m r m r)) ?_
  refine matEq_trans (matMul_congr_left _ m m r split) ?_
  refine matEq_trans (matEq_symm (matMul_assoc E U B m m m r)) ?_
  exact matEq_trans (matMul_congr_left B m m r comm)
    (matEq_trans (matMul_assoc U E B m m m r) (matMul_congr_right U m m r fixed))

theorem restrict_product
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (comm : Γ ⊢[PRAAx] commutes E V m)
    (prod : Γ ⊢[PRAAx] matEq W (matMul U V m m m) m m) :
    Γ ⊢[PRAAx] matEq (restrict B L W m r)
      (matMul (restrict B L U m r) (restrict B L V m r) r r r) r r := by
  refine matEq_trans ?_ (matEq_symm (matMul_assoc L _ _ r m r r))
  apply matMul_congr_right
  refine matEq_trans (matMul_congr_left B m m r prod) ?_
  refine matEq_trans (matMul_assoc U V B m m m r) ?_
  exact matEq_trans (matMul_congr_right U m m r (matEq_symm (intertwine split fixed comm)))
    (matEq_symm (matMul_assoc U B _ m m r r))

theorem isometry_of_intertwine {A : PTm n}
    (act : Γ ⊢[PRAAx] matEq (matMul B A m r r) (matMul U B m m r) m r)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G U m) :
    Γ ⊢[PRAAx] isMetricIsometry (metricGram G B m r) A r :=
  matEq_trans (matEq_symm (gram_product G B A m r r))
    (matEq_trans (metricGram_congr_matEq (matEq_refl G m m) act) (translate_gram G U B m r iso))

theorem restrict_isometry
    (split : Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul E B m m r) B m r)
    (comm : Γ ⊢[PRAAx] commutes E U m)
    (iso : Γ ⊢[PRAAx] isMetricIsometry G U m) :
    Γ ⊢[PRAAx] isMetricIsometry (metricGram G B m r) (restrict B L U m r) r :=
  isometry_of_intertwine (intertwine split fixed comm) iso

#print axioms intertwine
#print axioms restrict_product
#print axioms restrict_isometry

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
