import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.RationalRowSpanGaussianEmbedding

/-! # One table program for rational matrix multiplication

The row of the first factor supplies the coefficients for a linear
combination of rows of the second. The embedding lemma reads the result
as a Gaussian dot product. Neither a nonempty inner dimension nor
canonical input fractions are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalRectangularProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.Table (cell table)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_congr)
open RationalPolynomialGaussianEmbedding (coefficient_lookup subst_coefficients)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix combinationAt combination_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 3 :=
  combinationAt (fstT (sndT (var 2))) (sndT (sndT (var 2))) (entry (fstT (var 2)) (var 0)) (var 1)

def rect (A B M N K : PTm n) := table body M K (pairT A (pairT B N))

ipra_subst rect

theorem lookup (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rect A B M N K) i j ≐ combinationAt B N (entry A i) j := by
  ipra_table hi hj [body]

theorem embedded_dot (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] embed (cell (rect A B M N K) i j) ≐
      scalarDot (matrix A M N) (matrix B N K) N i j := by
  refine (embed_congr (lookup _ _ _ _ _ _ _ hi hj)).eqTrans
    ((combination_embedding B N K (entry A i) j hj).eqTrans ?_)
  unfold GaussianRationalRowSpan.combinationAt scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hi] using [subst_scalarData, subst_matrix, subst_coefficients]
  exact (GaussianRationalRowSpan.column_body_at _ _ _ _).eqTrans
    ((qmul_congr ((coefficient_lookup _ _ _ hk).eqTrans
      (matrix_lookup _ _ _ _ _ hi hk).eqSymm) (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms lookup
#print axioms embedded_dot

end LeanProofs.IPRA.Analysis.RationalRectangularProduct
