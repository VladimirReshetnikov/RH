import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadTensorRank
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedShort
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.RationalTableRows

/-! # The signed grid difference matrix in rational coordinates

Real-axis embedding gives the existing Gaussian table entry for entry.
Hence its rank computation applies to this integral matrix at every
dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.Analysis.SpreadTensorMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup tables_equal subst_table)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical ofGaussian_represents)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open RationalGaussianEmbedding (embed embed_congr embed_from_representation embed_canonical)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalRowSpanGaussianEmbedding (matrix_lookup subst_matrix)
open RationalPrimeValuationOrder (not_dvd_one_of_prime)
open RationalDeterminantPrimeIntegral (integral integral_normalize subst_integral)
open RationalMatrixAlgebra (integralRect integralRectRow integral_congr)
open SpreadRamifiedTensor (basis subst_basis)
open SpreadGaussianFold (scalar)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalFullRankSolver (gram_of_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def signedCell : PTm 3 :=
  let t := var 2
  normalize (basis (fstT t) (fstT (sndT t)) (sndT (sndT t)) (var 0) (var 1)) one

def rational (c z f : PTm n) :=
  table signedCell (c*pw (succ z) f) (c*pw z f) (pairT c (pairT z f))

ipra_subst rational

theorem signed_entry (c z f i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (c*pw (succ z) f))
    (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    Γ ⊢[PRAAx] cell (rational c z f) i j ≐ normalize (basis c z f i j) one := by
  refine (table_lookup signedCell _ _ (pairT c (pairT z f)) i j hi hj).eqTrans ?_
  ipra_eval [signedCell,subst_normalize,subst_basis]

theorem embed_signed (a : ZT n) :
    Γ ⊢[PRAAx] embed (normalize a one) ≐ scalar a :=
  canonical_unique _ _ _ _ (embed_canonical _) (ofGaussian_canonical _ _ (le_refl one))
    (le_refl one) (embed_from_representation _ a one (normalize_preserves_value a one (le_refl one)))
    (ofGaussian_represents _ _ (le_refl one))

theorem embedded (c z f : PTm n) :
    Γ ⊢[PRAAx] RationalRowSpanGaussianEmbedding.matrix (rational c z f)
      (c*pw (succ z) f) (c*pw z f) ≐ matrix c z f := by
  refine tables_equal _ _ _ _ _ _ ?_
  ipra_enter [hi,hj] using [subst_table,subst_rational,subst_cell]
  ipra_scope [i,j] sh Δ shifting [c,z,f]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_congr (signed_entry c' z' f' i j hi hj)).eqTrans
      ((embed_signed _).eqTrans (entry c' z' f' i j hi hj).eqSymm))

theorem rational_rank (c z f : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    Γ ⊢[PRAAx] rank (RationalRowSpanGaussianEmbedding.matrix (rational c z f) m k) m k ≐ k := by
  intro m k
  ipra_rw [embedded c z f] using [subst_rank]
  exact full_rank c z f hc hz

theorem rational_integral (p c z f : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (rational c z f) (c*pw (succ z) f) (c*pw z f) := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp] using [subst_prime,subst_integral,subst_cell,subst_rational]
  exact integral_congr (.eqRefl _) (signed_entry _ _ _ _ _ hi hj).eqSymm
    (integral_normalize _ _ _ hp (le_refl one) (not_dvd_one_of_prime hp))

theorem rational_gram (G c z f : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (sym : Γ ⊢[PRAAx] symmetric G (c*pw (succ z) f))
    (piv : Γ ⊢[PRAAx] positivePivots G (c*pw (succ z) f)) :
    Γ ⊢[PRAAx] positivePivots (metricGram G (rational c z f) (c*pw (succ z) f) (c*pw z f))
      (c*pw z f) :=
  gram_of_rank _ _ _ _ sym piv (rational_rank c z f hc hz)

#print axioms rational_gram
#print axioms embedded
#print axioms rational_rank
#print axioms rational_integral

end LeanProofs.IPRA.Analysis.SpreadTensorMatrix
