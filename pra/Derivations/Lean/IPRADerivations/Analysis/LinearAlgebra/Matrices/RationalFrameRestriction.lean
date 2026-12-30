import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantAction
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFullRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReaderGramFloor

/-! # Restricting a rational frame operator to an invariant subspace

If the independent columns of V lie in the span of W, then WᵀV also
has independent columns. When WWᵀV = VT, its Gram matrix is (VᵀV)T.
Thus the restriction T is nonsingular even if W has dependent columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalFrameRestriction

open_ipra

open GaussianRationalRowIndependence (transpose)
open RationalFullRankSolver (fullColumns full_of_recovery)
open RationalMatrixAlgebra
open RationalMatrixTranspose (transpose_congr_matEq transpose_matMul transpose_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W V Z T m b k : PTm n}

theorem gram_full (rank : Γ ⊢[PRAAx] fullColumns V m k) :
    Γ ⊢[PRAAx] fullColumns (matMul (transpose V m k) V k m k) k k :=
  RationalFullRank.full_of_nonzero _ _ (RationalLocalClearing.gram_nonzero rank)

/-- Zᵀ recovers VᵀV from WᵀV. -/
theorem analysis_full (rank : Γ ⊢[PRAAx] fullColumns V m k)
    (span : Γ ⊢[PRAAx] matEq (matMul W Z m b k) V m k) :
    Γ ⊢[PRAAx] fullColumns (matMul (transpose W m b) V b m k) b k := by
  refine full_of_recovery (A := transpose Z b k) (gram_full rank) ?_
  ipra_mat_mul [matEq_symm (transpose_congr_matEq span), transpose_matMul W Z m b k]

/-- The two Gram matrices determine the restricted action. -/
theorem gram_mul_action
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul (transpose W m b) V b m k) m b k) m k) :
    let A := matMul (transpose W m b) V b m k
    Γ ⊢[PRAAx] matEq (matMul (transpose A b k) A k b k)
      (matMul (matMul (transpose V m k) V k m k) T k k k) k k := by
  dsimp only
  ipra_mat_mul [transpose_matMul (transpose W m b) V b m k, transpose_transpose W m b, act]

theorem action_full (rank : Γ ⊢[PRAAx] fullColumns V m k)
    (span : Γ ⊢[PRAAx] matEq (matMul W Z m b k) V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul (transpose W m b) V b m k) m b k) m k) :
    Γ ⊢[PRAAx] fullColumns T k k :=
  full_of_recovery (gram_full (analysis_full rank span)) (gram_mul_action act)

theorem det_nonzero (rank : Γ ⊢[PRAAx] fullColumns V m k)
    (span : Γ ⊢[PRAAx] matEq (matMul W Z m b k) V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul (transpose W m b) V b m k) m b k) m k) :
    Γ ⊢[PRAAx] nonzero (determinant T k) :=
  RationalDeterminantAction.det_nonzero (action_full rank span act)

#print axioms gram_full
#print axioms analysis_full
#print axioms gram_mul_action
#print axioms action_full
#print axioms det_nonzero

end LeanProofs.IPRA.Analysis.RationalFrameRestriction
