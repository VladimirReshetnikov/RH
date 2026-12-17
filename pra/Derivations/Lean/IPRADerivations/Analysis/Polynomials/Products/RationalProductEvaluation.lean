import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialMatrix
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalGraphEvaluation
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-! # Rectangular evaluation and constant changes of coordinates

Evaluate the entries with the declared degree bound. Both an ordinary
polynomial matrix product and a constant right change then become
products of Gaussian rational matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalPolynomialMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalMatrixFiniteSums (scalarDot)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open RationalGraphColumns (changeTable change_evaluation)
open RationalPolynomialDot (value subst_value evaluation)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h m k i j : PTm n}

private def sampleBody : PTm 3 :=
  let x := var 2
  value (cell (fstT x) (var 0) (var 1)) (fstT (sndT x)) (sndT (sndT x))

def sample (A d h k z : PTm n) :=
  table sampleBody h k (pairT A (pairT d z))

ipra_subst sample [subst_table]

theorem sample_at (A d z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (sample A d h k z) i j ≐ value (cell A i j) d z := by
  refine (table_lookup sampleBody h k (pairT A (pairT d z)) i j hi hj).eqTrans ?_
  ipra_eval [sampleBody,subst_value,subst_cell]

theorem product_value (P A d m z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (product P A d h m k) i j) (d+d) z ≐
      cell (rightMap (sample P d h m z) (sample A d m k z) h m k) i j := by
  refine (RationalPolynomialDot.congr (lookup _ _ _ _ _ _ _ _ hi hj)).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine evaluation _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [ht] with [hi,hj] using [subst_sample,subst_transpose]
  exact .andI ((sample_at _ _ _ hi ht).eqTrans
    (RationalPolynomialDot.congr (transpose_lookup _ _ _ _ _ ht hi).eqSymm))
      (sample_at _ _ _ ht hj)

theorem change_value (P B d m z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (changeTable P B h m k d) i j) d z ≐
      cell (rightMap (sample P d h m z) (matrix B m k) h m k) i j := by
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm
  refine change_evaluation _ _ _ _ _ _ _ _ _ _ _ hi hj ?_
  ipra_enter [ht] with [hi,hj] using [subst_sample,subst_matrix]
  exact .andI (sample_at _ _ _ hi ht) (matrix_lookup _ _ _ _ _ ht hj)

#print axioms product_value
#print axioms change_value

end LeanProofs.IPRA.Analysis.RationalPolynomialMatrix
