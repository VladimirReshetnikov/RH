import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDotRows
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedDot
import IPRADerivations.Analysis.Polynomials.Products.RationalDiagonalTail
import IPRADerivations.Analysis.Polynomials.Products.RationalProductEvaluation

/-! # Changing a row of polynomial dot products

Matrix associativity moves a constant right change past a polynomial left factor.
Only the chosen row and output column require local bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 8900

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open RationalArithmetic (multiply)
open RationalGraphColumns (changeTable subst_changeTable)
open RationalPolynomialMatrix (sample sample_at subst_sample change_value)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalWeightedDot (column weighted_dot)
open RationalWeightedLocal (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Equal rows can occupy different positions in the two input tables. -/
theorem GaussianRationalMatrixFiniteSums.scalar_dot_rows (X Y Z k i r j : PTm n)
    (row : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      cell (Syn.shift X) (Syn.shift i) (var 0) ≐ cell (Syn.shift Y) (Syn.shift r) (var 0))) :
    Γ ⊢[PRAAx] scalarDot X Z k i j ≐ scalarDot Y Z k r j := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (row.allOpen.wk.impE ht) (.eqRefl _)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

namespace RationalPolynomialDot

variable {p u v F D A B h b s k l i r j d : PTm n}

theorem sampled_dot (F D d b z : PTm n) (hr : Γ ⊢[PRAAx] lt r s) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (dot F D d r j b) (d+d) z ≐
      cell (rightMap (transpose (sample F d b s z) b s) (sample D d b k z) s b k) r j := by
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hr hj).eqSymm
  refine evaluation _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [ht] with [hr,hj] using [subst_sample,subst_transpose]
  exact .andI ((transpose_lookup _ _ _ _ _ hr ht).eqTrans (sample_at _ _ _ ht hr)) (sample_at _ _ _ ht hj)

theorem changed_dot_at (B z : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (hr : Γ ⊢[PRAAx] lt r s) (hj : Γ ⊢[PRAAx] lt j l)
    (row : Γ ⊢[PRAAx] dotRow A F D d b k i r) :
    Γ ⊢[PRAAx] value (cell (changeTable A B h k l (d+d)) i j) (d+d) z ≐
      value (dot F (changeTable D B b k l d) d r j b) (d+d) z := by
  let X := transpose (sample F d b s z) b s
  let Y := sample D d b k z
  let Z := matrix B k l
  have assoc := right_map_assoc_at X Y Z s b k l r j hr hj
  refine (change_value _ _ _ _ _ hi hj).eqTrans ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine Prf.eqTrans ?_ ((right_map_cell _ _ _ _ _ _ _ hr hj).eqSymm.eqTrans (assoc.eqTrans ?_))
  · refine GaussianRationalMatrixFiniteSums.scalar_dot_rows _ _ _ _ _ _ _ ?_
    ipra_enter [ht] with [hi,hr,row] using [X,Y,subst_dotRow,subst_rightMap,subst_transpose,subst_sample]
    exact (sample_at _ _ _ hi ht).eqTrans ((sameDot_at _ (dotRow_at row ht)).eqTrans
      (sampled_dot _ _ _ _ _ hr ht))
  · refine (right_map_cell _ _ _ _ _ _ _ hr hj).eqTrans (Prf.eqSymm ?_)
    refine evaluation _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [ht] with [hr,hj] using [X,Y,Z,subst_rightMap,subst_matrix,subst_sample,subst_transpose,
      subst_changeTable]
    exact .andI ((transpose_lookup _ _ _ _ _ hr ht).eqTrans (sample_at _ _ _ ht hr))
      (change_value _ _ _ _ _ ht hj).eqSymm

theorem changed_dot (B z : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j l)
    (row : Γ ⊢[PRAAx] dotRow A F D d b k i r) :
    Γ ⊢[PRAAx] value (cell (changeTable A B h k l (d+d)) i j) (d+d) z ≐
      value (dot F (changeTable D B b k l d) d r j b) (d+d) z :=
  changed_dot_at B z hi (le_refl (succ r)) hj row

theorem weighted_changed_dot (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j l)
    (row : Γ ⊢[PRAAx] dotRow A F D d b k i r)
    (cf : Γ ⊢[PRAAx] column p u F b d r)
    (cd : Γ ⊢[PRAAx] column p v (changeTable D B b k l d) b d j) :
    Γ ⊢[PRAAx] coefficients p (multiply u v) (cell (changeTable A B h k l (d+d)) i j) (succ (d+d)) := by
  refine RationalWeightedLocal.of_values ?_ (weighted_dot hp cf cd)
  ipra_enter with [hi,hj,row] using [subst_cell,subst_dot,subst_value,subst_dotRow,subst_changeTable]
  exact changed_dot _ _ hi hj row

#print axioms changed_dot
#print axioms weighted_changed_dot

end RationalPolynomialDot

end LeanProofs.IPRA.Analysis
