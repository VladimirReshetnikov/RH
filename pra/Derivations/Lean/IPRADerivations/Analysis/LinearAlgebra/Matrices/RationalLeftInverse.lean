import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRankSolver
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Computing a rational left inverse from rectangular rank

Express each row of the identity in the span of the embedded rows.
Taking real parts produces a rational left inverse without choosing
a square minor. This supplies positive Gram pivots in every positive
definite metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalOriginalSpanRank (weights original_witness)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length)
open RationalRowSpanGaussianEmbedding (matrix matrix_shape realVector combination_lookup
  membership_real_part membership_at combination_congr)
open RationalMatrixAlgebra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (embed_equal embed_congr rational_equal_of_embed)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fullColumns (A m k : PTm n) := rank (matrix A m k) m k ≐ k

def leftRow (A m k i : PTm n) :=
  realVector (weights (matrix A m k) m k (coefficients (entry (identityMat k) i) k)) m

private def leftBody : PTm 2 :=
  let x := var 1
  leftRow (fstT x) (fstT (sndT x)) (sndT (sndT x)) (var 0)

def leftInverse (A m k : PTm n) := sequence leftBody k (pairT A (pairT m k))

ipra_subst fullColumns
ipra_subst leftRow
ipra_subst leftInverse

theorem left_row (A m k i : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] entry (leftInverse A m k) i ≐ leftRow A m k i := by
  refine (sequence_decode leftBody (x := pairT A (pairT m k)) hi).eqTrans ?_
  ipra_eval [leftBody]

theorem left_cell (A m k i j : PTm n) (h : Γ ⊢[PRAAx] fullColumns A m k)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (leftInverse A m k) A k m k) i j)
      (cell (identityMat k) i j) := by
  let v := entry (identityMat k) i
  have witness := original_witness (matrix A m k) m k (coefficients v k)
    (matrix_shape A m k) h (coefficients_length v k)
  have mem := membership_real_part A m k _ v witness.andE₂.andE₂.andE₂
  have coeff := combination_congr (.eqRefl A) (.eqRefl m) (left_row A m k i hi) (.eqRefl j)
  apply rational_equal_of_embed
  exact (embed_congr ((matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans coeff)).eqTrans
    ((embed_congr (combination_lookup A m k (leftRow A m k i) j hj).eqSymm).eqTrans
      (embed_equal _ _ (membership_at A m k _ v j mem hj)).eqSymm)

theorem left_inverse (A m k : PTm n) (h : Γ ⊢[PRAAx] fullColumns A m k) :
    Γ ⊢[PRAAx] matEq (matMul (leftInverse A m k) A k m k) (identityMat k) k k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_fullColumns,subst_rationalEq,subst_cell,subst_matMul,
    subst_leftInverse,subst_identityMat]
  exact left_cell _ _ _ _ _ h hi hj

theorem gram_of_rank (G A m k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] fullColumns A m k) :
    Γ ⊢[PRAAx] positivePivots (metricGram G A m k) k :=
  positivePivots_metricGram_of_leftInv G _ A m k sym piv (left_inverse A m k h)

#print axioms left_inverse
#print axioms gram_of_rank

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
