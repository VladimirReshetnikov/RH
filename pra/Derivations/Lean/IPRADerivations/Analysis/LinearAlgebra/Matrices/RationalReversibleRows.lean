import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndividualRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

/-! # Row tests for a weighted sum from a symmetric incidence matrix

Suppose F records the values at the vertices and E gives the edge
weights. Test one row of EF at a time. Reversing the edges turns
the outgoing totals W = EZ into coefficients for the original sum
WᵀF = Zᵀ(EF). Parallel edges can be retained with multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra


open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul)
open RationalPositiveDefiniteInverse (symmetric_to_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B E F W Z b r m l t : PTm n}

theorem aggregate_of_tests (h : Γ ⊢[PRAAx] productTests B E F b m r t)
    (weights : Γ ⊢[PRAAx] matEq W (matMul Z E l r t) l t) :
    Γ ⊢[PRAAx] inRows B (matMul W F l t m) b m l :=
  inRows_of_matEq (matEq_trans (matMul_congr_left F l t m weights) (matMul_assoc _ _ _ _ _ _ _))
    (inRows_mul Z l (product_of_tests h))

theorem reverse_weights (sym : Γ ⊢[PRAAx] symmetric E r)
    (total : Γ ⊢[PRAAx] matEq W (matMul E Z r r l) r l) :
    Γ ⊢[PRAAx] matEq (transpose W r l) (matMul (transpose Z r l) E l r r) l r :=
  ipra_chain matEq_trans [transpose_congr_matEq total, transpose_matMul _ _ _ _ _,
    matMul_congr_right _ _ _ _ (symmetric_to_matEq_transpose sym)]

theorem aggregate_of_symmetry (h : Γ ⊢[PRAAx] productTests B E F b m r r)
    (sym : Γ ⊢[PRAAx] symmetric E r)
    (total : Γ ⊢[PRAAx] matEq W (matMul E Z r r l) r l)
    (sum : Γ ⊢[PRAAx] matEq A (matMul (transpose W r l) F l r m) l m) :
    Γ ⊢[PRAAx] inRows B A b m l :=
  inRows_of_matEq sum (aggregate_of_tests h (reverse_weights sym total))

#print axioms aggregate_of_tests
#print axioms reverse_weights
#print axioms aggregate_of_symmetry

end LeanProofs.IPRA.Analysis.RationalInnerInverse
