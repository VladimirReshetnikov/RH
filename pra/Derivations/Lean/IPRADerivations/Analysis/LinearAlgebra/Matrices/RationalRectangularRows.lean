import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareComposition
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegralBuffers
import IPRADerivations.Core.EvalTactics

/-! # Rectangular rational products preserve integrality at a prime -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalRectangularProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums (scalar_body_at scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix
  subst_integralRow subst_integral integral_multiply integral_sum integralTerms)
open RationalGaussianEmbedding (embed embed_congr)
open RationalMatrixProductDeterminant (product product_cell)
open RationalPolynomialGaussianEmbedding (coefficient_lookup)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup combinationAt subst_combinationAt
  columnBody column_body_at combination_embedding)
open RationalIntegralBuffers (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 3 :=
  combinationAt (fstT (sndT (var 2))) (sndT (sndT (var 2))) (entry (fstT (var 2)) (var 0)) (var 1)

def rect (A B M N K : PTm n) := table body M K (pairT A (pairT B N))

def rows (p A M K : PTm n) := Fm.all (lt (var 0) (Syn.shift M) ⟶
  integralRow (Syn.shift p) (Syn.shift A) (Syn.shift K) (var 0))

ipra_subst rect
ipra_subst rows [subst_integralRow,Syn.subst_shift,Syn.shift_subst]

theorem at_cell {p A M K i j : PTm n} (h : Γ ⊢[PRAAx] rows p A M K)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) : Γ ⊢[PRAAx] integral p (cell A i j) := by
  ipra_specialize h at i as r with [hi] using [rows,subst_integralRow]
  ipra_elim r at j with [hj] using [integralRow,subst_integral,subst_cell]

theorem lookup (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rect A B M N K) i j ≐ combinationAt B N (entry A i) j := by
  refine (table_lookup body M K _ i j hi hj).eqTrans ?_
  ipra_eval [body]

theorem compose (p A B M N K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rows p A M N) (b : Γ ⊢[PRAAx] rows p B N K) :
    Γ ⊢[PRAAx] rows p (rect A B M N K) M K := by
  unfold rows integralRow
  ipra_enter [hi,hj] with [hp,a,b] using [Fermat.subst_prime,subst_rows,subst_rect]
  ipra_scope [i,j] sh Δ shifting [p,A,B,M,N,K]
  refine transfer _ (lookup _ _ _ _ _ _ _ hi hj) (integral_sum columnBody p'
    (columnData B' (entry A' i) j) N' hp ?_)
  unfold integralTerms
  ipra_enter [hk] with [hp,a,b,hi,hj] using [Fermat.subst_prime,subst_rows,
    subst_integral,subst_columnData,subst_entry]
  exact transfer _ (column_body_at _ _ _ _) (integral_multiply _ _ _ hp
    (at_cell a hi hk) (at_cell b hk hj))

theorem embedded (A B M N K i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] embed (cell (rect A B M N K) i j) ≐
      cell (rightMap (matrix A M N) (matrix B N K) M N K) i j := by
  refine (embed_congr (lookup _ _ _ _ _ _ _ hi hj)).eqTrans
    ((combination_embedding B N K (entry A i) j hj).eqTrans
      (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))
  unfold GaussianRationalRowSpan.combinationAt GaussianRationalMatrixFiniteSums.scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hi] using [GaussianRationalMatrixFiniteSums.subst_scalarData,
    RationalRowSpanGaussianEmbedding.subst_matrix, RationalPolynomialGaussianEmbedding.subst_coefficients]
  exact (GaussianRationalRowSpan.column_body_at _ _ _ _).eqTrans
    ((qmul_congr ((coefficient_lookup _ _ _ hk).eqTrans
      (matrix_lookup _ _ _ _ _ hi hk).eqSymm) (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms compose
#print axioms embedded

end LeanProofs.IPRA.Analysis.RationalRectangularProduct
