import IPRADerivations.Analysis.Polynomials.Products.RationalProductEvaluation
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalGraphResponse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScalarDotReverse

/-! # Transport of selected polynomial columns through a frame

A constant selection in the first k coordinate columns stays the same
selection after left multiplication by a polynomial matrix. This holds
also when the coordinate table is stored transposed. No assumption on
the later columns is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.RationalPolynomialMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalar_dot_reverse)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open RationalGraphColumns (changeTable subst_changeTable response response_of_values
  responseValues subst_responseValues responseValues_at)
open RationalMatrixAlgebra (scalar_dot_congr_cells)
open RationalPolynomialDot (value subst_value)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P A D B h l m k d i j : PTm n}

theorem sample_transpose (A d z : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (sample (transpose A k h) d h k z) i j ≐ cell (sample A d k h z) j i :=
  (sample_at _ _ _ hi hj).eqTrans
    ((RationalPolynomialDot.congr (transpose_lookup _ _ _ _ _ hi hj)).eqTrans
      (sample_at _ _ _ hj hi).eqSymm)

theorem reversed (A P d l z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (transpose (product A (transpose P h l) d k l h) k h) i j) (d+d) z ≐
      value (cell (product P (transpose A k l) d h l k) i j) (d+d) z := by
  refine (RationalPolynomialDot.congr (transpose_lookup _ _ _ _ _ hi hj)).eqTrans
    ((product_value _ _ _ _ _ hj hi).eqTrans (Prf.eqTrans ?_ (product_value _ _ _ _ _ hi hj).eqSymm))
  refine (right_map_cell _ _ _ _ _ _ _ hj hi).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  apply scalar_dot_reverse
  ipra_enter [ht] with [hi,hj] using [subst_sample,subst_transpose]
  exact .andI (sample_transpose _ _ _ ht hj).eqSymm (sample_transpose _ _ _ ht hi)

theorem coordinate_at (z : PTm n) (hk : Γ ⊢[PRAAx] le k l)
    (eq : Γ ⊢[PRAAx] responseValues A D B h m k d)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (sample A d h l z) i j ≐
      cell (rightMap (sample D d h m z) (matrix B m k) h m k) i j := by
  refine (sample_at _ _ _ hi (lt_of_lt_of_le hj hk)).eqTrans
    (Prf.eqTrans ?_ (change_value _ _ _ _ _ hi hj))
  have e := responseValues_at eq hi hj
  ipra_elim e at z using [subst_value]

theorem product_selection (P h z : PTm n) {r : PTm n}
    (hk : Γ ⊢[PRAAx] le k l) (eq : Γ ⊢[PRAAx] responseValues A D B r m k d)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (product P A d h r l) i j) (d+d) z ≐
      value (cell (changeTable (product P D d h r m) B h m k (d+d)) i j) (d+d) z := by
  let X := sample P d h r z
  let Y := sample D d r m z
  let Z := matrix B m k
  have h₁ := lt_of_lt_of_le hj hk
  refine (product_value _ _ _ _ _ hi h₁).eqTrans
    (Prf.eqTrans ?_ (change_value _ _ _ _ _ hi hj).eqSymm)
  refine Prf.eqTrans ?_ ((right_map_assoc_at X Y Z h r m k i j hi hj).eqSymm.eqTrans ?_)
  · refine (right_map_cell _ _ _ _ _ _ _ hi h₁).eqTrans
      (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
    refine scalar_dot_congr_cells _ _ _ _ _ _ _ (.allI (.impI (.eqRefl _))) ?_
    ipra_enter [ht] with [hk,eq,hj] using [Y,Z,subst_sample,subst_rightMap,subst_matrix,subst_responseValues]
    exact coordinate_at _ hk eq ht hj
  · refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
      (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
    refine scalar_dot_congr_cells _ _ _ _ _ _ _ ?_ (.allI (.impI (.eqRefl _)))
    ipra_enter [ht] with [hi] using [X,Y,subst_product,subst_sample,subst_rightMap]
    exact ((sample_at _ _ _ hi ht).eqTrans (product_value _ _ _ _ _ hi ht)).eqSymm

theorem product_response (P h : PTm n) {r : PTm n}
    (hk : Γ ⊢[PRAAx] le k l) (eq : Γ ⊢[PRAAx] responseValues A D B r m k d) :
    Γ ⊢[PRAAx] response (product P A d h r l) (product P D d h r m) B h m k (d+d) := by
  apply response_of_values
  unfold responseValues
  ipra_enter [hi,hj] with [hk,eq] using [subst_value,subst_cell,subst_product,subst_changeTable,
    subst_responseValues]
  ipra_enter [] with [hi,hj,hk,eq] using [subst_value,subst_cell,subst_product,subst_changeTable,
    subst_responseValues]
  exact product_selection _ _ _ hk eq hi hj

theorem transpose_response (P h : PTm n) {r : PTm n}
    (hk : Γ ⊢[PRAAx] le k l) (eq : Γ ⊢[PRAAx] responseValues (transpose A l r) D B r m k d) :
    Γ ⊢[PRAAx] response (transpose (product A (transpose P h r) d l r h) l h)
      (product P D d h r m) B h m k (d+d) := by
  apply response_of_values
  unfold responseValues
  ipra_enter [hi,hj] with [hk,eq] using [subst_value,subst_cell,subst_product,subst_changeTable,
    subst_transpose,subst_responseValues]
  ipra_enter [] with [hi,hj,hk,eq] using [subst_value,subst_cell,subst_product,subst_changeTable,
    subst_transpose,subst_responseValues]
  exact (reversed _ _ _ _ _ hi (lt_of_lt_of_le hj hk)).eqTrans (product_selection _ _ _ hk eq hi hj)

#print axioms product_response
#print axioms transpose_response

end LeanProofs.IPRA.Analysis.RationalPolynomialMatrix
