import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExtensionTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageComparison

/-! # Moving a pair of actions through an extended test

Only the second action has to preserve the embedded space.
The first may have components outside it. A cyclic rotation
under the trace absorbs the reader and basis into its restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 18700

namespace LeanProofs.IPRA.Analysis.RationalInvariantSubspace

open_ipra


open RationalMatrixAlgebra
open RationalMatrixAverages (test)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M P Q V B L T X k v : PTm n}

theorem test_restrict_product
    (prod : Γ ⊢[PRAAx] matEq V (matMul M P k k k) k k)
    (link : Γ ⊢[PRAAx] matEq (matMul B Q k v v) (matMul P B k k v) k v)
    (ext : Γ ⊢[PRAAx] matEq (extension B L T k v) X k k) :
    Γ ⊢[PRAAx] test (restrict B L M k v) (matMul Q T v v v) v ≐ test V X k := by
  refine Prf.eqTrans ?_ (matTrace_congr_matEq (matEq_matMul (matEq_symm prod) ext))
  unfold test restrict extension
  ipra_mat_trace [link]

#print axioms test_restrict_product

end LeanProofs.IPRA.Analysis.RationalInvariantSubspace
