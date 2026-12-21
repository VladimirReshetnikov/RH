import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPivotAgreement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramPullback

/-! # Rectangular Gram blocks and positive pivots on initial columns

The two groups of columns may overlap or have different sizes. The
corresponding block of the Gram matrix is their matrix of pairings.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGramPrefix

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalBlockMatrices (subMat)
open RationalLocalDefect (matMul_subMat_rows subMat_matMul_code)
open RationalSymmetricFactorization (positivePivots)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMatrixTranspose (transpose_congr_matEq)
open RationalBlockTriangular (transpose_subMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The pairings are independent of how the columns of `V` are represented. -/
theorem metric_gram_block_code {X Y V m r i j u v : PTm n} (G : PTm n)
    (hi : Γ ⊢[PRAAx] le (i + u) r) (hj : Γ ⊢[PRAAx] le (j + v) r)
    (hx : Γ ⊢[PRAAx] matEq (subMat V zero i m u) X m u)
    (hy : Γ ⊢[PRAAx] matEq (subMat V zero j m v) Y m v) :
    Γ ⊢[PRAAx] subMat (metricGram G V m r) i j u v ≐
      matMul (matMul (transpose X m u) G u m m) Y u m v := by
  let A := transpose V m r
  have tx := matEq_trans (transpose_subMat V m r i u hi) (transpose_congr_matEq hx)
  have left := matEq_trans (matEq_symm (matMul_subMat_rows A G i u r m m hi))
    (matMul_congr_left G u m m tx)
  exact (subMat_matMul_code (matMul A G r m m) V i j u v r m r hi hj).eqTrans
    (product_code (matEq_matMul left hy))

theorem metric_gram_block (G V m r i j u v : PTm n)
    (hi : Γ ⊢[PRAAx] le (i+u) r) (hj : Γ ⊢[PRAAx] le (j+v) r) :
    let X := subMat V zero i m u
    let Y := subMat V zero j m v
    Γ ⊢[PRAAx] matEq (subMat (metricGram G V m r) i j u v)
      (matMul (matMul (transpose X m u) G u m m) Y u m v) u v := by
  intro X Y
  exact matEq_of_eq (metric_gram_block_code G hi hj (matEq_refl X m u) (matEq_refl Y m v))

theorem metric_gram_prefix (G V m r u : PTm n) (hu : Γ ⊢[PRAAx] le u r) :
    Γ ⊢[PRAAx] matEq (subMat (metricGram G V m r) zero zero u u)
      (metricGram G (subMat V zero zero m u) m u) u u := by
  have h := le_congr (zero_add u).eqSymm (.eqRefl r) hu
  exact metric_gram_block G V m r zero zero u u h h

theorem positive_prefix (G V m r u : PTm n) (hu : Γ ⊢[PRAAx] le u r)
    (piv : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r) :
    Γ ⊢[PRAAx] positivePivots (metricGram G (subMat V zero zero m u) m u) u :=
  RationalPivotAgreement.positive_of_block hu (metric_gram_prefix G V m r u hu) piv

#print axioms metric_gram_block_code
#print axioms metric_gram_block
#print axioms positive_prefix

end LeanProofs.IPRA.Analysis.RationalGramPrefix
