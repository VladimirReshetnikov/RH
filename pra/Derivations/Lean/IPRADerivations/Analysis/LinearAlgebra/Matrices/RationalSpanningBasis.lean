import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAbsorbedImages
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction

/-! # A square basis chosen from a spanning list

A right inverse makes the product with the list the identity. Its trace
therefore gives the full ambient dimension as the selected rank. Select
in the identity metric once, so the same original columns work for every
metric used to measure length, every local map and every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralBlocks (integerRect subst_integerRect rectTests integer_of_rectTests integral_of_integer)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_id)
open RationalOrthogonalBasis (absorbBasis absorbIdx absorbIdxMatch subst_absorbBasis
  subst_absorbIdx subMat_full natCode_inj)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalFullRankSolver (fullColumns subst_fullColumns right_inverse full_of_left_inverse)
open RationalIdentityMetric (sym pivots)
open RationalDivision (rationalEq_of_eq)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalSelectedColumns (integral_selected_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W G F b s k H ℓ : PTm n}

def spanningBasis (W b s : PTm n) := absorbBasis (identityMat b) zero W b zero s
def spanningIndices (W b s : PTm n) := absorbIdx (identityMat b) zero W b zero s

ipra_subst spanningBasis [subst_absorbBasis,subst_identityMat]
ipra_subst spanningIndices [subst_absorbIdx,subst_identityMat]

theorem selected_rank_of_right_inverse {R : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G b) (gp : Γ ⊢[PRAAx] positivePivots G b)
    (inv : Γ ⊢[PRAAx] matEq (matMul W R b s b) (identityMat b) b b) :
    Γ ⊢[PRAAx] selectedRank G W b s ≐ b := by
  have fixed := matEq_trans (matMul_congr_left W b b s inv) (matMul_id_left W b s)
  have tr := trace_of_retraction G W R b s gs gp fixed
  exact natCode_inj (rationalEq_of_eq
    (tr.eqSymm.eqTrans ((matTrace_congr_matEq inv).eqTrans (matTrace_id b))))

theorem selected_rank_full (h : Γ ⊢[PRAAx] fullColumns (transpose W b s) s b) :
    Γ ⊢[PRAAx] selectedRank (identityMat b) W b s ≐ b :=
  selected_rank_of_right_inverse (sym b) (pivots b) (right_inverse W b s h)

theorem spanning_selection (h : Γ ⊢[PRAAx] fullColumns (transpose W b s) s b) :
    Γ ⊢[PRAAx] absorbIdxMatch (spanningBasis W b s) W b zero (spanningIndices W b s) b s :=
  (select_prefix (identityMat b) W b s b (sym b) (pivots b)
    (le_congr (selected_rank_full h) (.eqRefl _) (le_refl _))).andE₂

theorem spanning_left_inverse (h : Γ ⊢[PRAAx] fullColumns (transpose W b s) s b) :
    Γ ⊢[PRAAx] matEq (matMul (reader (identityMat b) W b s b) (spanningBasis W b s) b b b)
      (identityMat b) b b := by
  have left := (selected_factorization (Γ := Γ) (identityMat b) W b s (sym b) (pivots b)).andE₂.andE₂
  ipra_rw [selected_rank_full h] at left using [subst_matEq,subst_matMul,subst_reader,subst_identityMat]
  exact left

theorem spanning_nonsingular (h : Γ ⊢[PRAAx] fullColumns (transpose W b s) s b) :
    Γ ⊢[PRAAx] nonzero (determinant (spanningBasis W b s) b) :=
  nonzero_det_of_left_inverse _ _ _ (spanning_left_inverse h)

theorem spanning_cap (h : Γ ⊢[PRAAx] fullColumns (transpose W b s) s b)
    (cap : Γ ⊢[PRAAx] columnCap G W b s H) :
    Γ ⊢[PRAAx] columnCap G (spanningBasis W b s) b b H :=
  cap_congr (subMat_full _ _ _) (selected_cap _ _ _ _ _ _ _ _ (spanning_selection h) cap)

theorem spanning_integral (h : Γ ⊢[PRAAx] fullColumns (transpose W b s) s b)
    (hp : Γ ⊢[PRAAx] prime ℓ)
    (int : Γ ⊢[PRAAx] integralRect ℓ (matMul F W k b s) k s) :
    Γ ⊢[PRAAx] integralRect ℓ (matMul F (spanningBasis W b s) k b b) k b :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_right F k b b (matEq_symm (subMat_full _ _ _)))
    (integral_selected_columns _ _ _ _ _ _ _ _ _ _ hp (spanning_selection h) int)

theorem spanning_integer_image (h : Γ ⊢[PRAAx] fullColumns (transpose W b s) s b)
    (int : Γ ⊢[PRAAx] integerRect (matMul F W k b s) k s) :
    Γ ⊢[PRAAx] integerRect (matMul F (spanningBasis W b s) k b b) k b := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [h,int] using [rectTests,subst_prime,subst_integralRect,
    subst_matMul,subst_spanningBasis,subst_integerRect,subst_fullColumns,subst_transpose]
  exact spanning_integral h hp (integral_of_integer hp int)

theorem spanning_basis (h : Γ ⊢[PRAAx] fullColumns (transpose W b s) s b)
    (cap : Γ ⊢[PRAAx] columnCap G W b s H) (hp : Γ ⊢[PRAAx] prime ℓ)
    (int : Γ ⊢[PRAAx] integralRect ℓ (matMul F W k b s) k s) :
    let B := spanningBasis W b s
    Γ ⊢[PRAAx] fullColumns B b b ⋏ columnCap G B b b H ⋏
      integralRect ℓ (matMul F B k b b) k b :=
  .andI (full_of_left_inverse (spanning_left_inverse h))
    (.andI (spanning_cap h cap) (spanning_integral h hp int))

#print axioms selected_rank_full
#print axioms spanning_selection
#print axioms spanning_nonsingular
#print axioms spanning_integer_image
#print axioms spanning_basis

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
