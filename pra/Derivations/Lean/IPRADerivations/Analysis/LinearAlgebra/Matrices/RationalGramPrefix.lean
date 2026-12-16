import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Positive Gram pivots on every initial block of columns -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalGramPrefix

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalBlockMatrices (subMat)
open RationalLocalDefect (matMul_subMat_rows)
open RationalSymmetricFactorization (positivePivots)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (positivePivots_congr positivePivots_congr_matEq)
open private subMat_matMul transpose_subMat positivePivots_prefix_of_sum from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem metric_gram_prefix (G V m r u : PTm n) (hu : Γ ⊢[PRAAx] le u r) :
    Γ ⊢[PRAAx] matEq (subMat (metricGram G V m r) zero zero u u)
      (metricGram G (subMat V zero zero m u) m u) u u := by
  let A := transpose V m r
  let Y := subMat V zero zero m u
  have h := le_congr (zero_add u).eqSymm (.eqRefl r) hu
  have left := matEq_trans (matEq_symm (matMul_subMat_rows A G zero u r m m h))
    (matMul_congr_left G u m m (transpose_subMat V m r zero u h))
  exact matEq_trans (subMat_matMul (matMul A G r m m) V zero zero u u r m r h h)
    (matMul_congr_left Y u m u left)

theorem positive_prefix (G V m r u : PTm n) (hu : Γ ⊢[PRAAx] le u r)
    (piv : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r) :
    Γ ⊢[PRAAx] positivePivots (metricGram G (subMat V zero zero m u) m u) u :=
  positivePivots_congr_matEq (metric_gram_prefix G V m r u hu)
    (positivePivots_prefix_of_sum _ u (PTm.monus r u)
      (positivePivots_congr (.eqRefl _) (eq_add_of_le hu) piv))

#print axioms positive_prefix

end LeanProofs.IPRA.Analysis.RationalGramPrefix
