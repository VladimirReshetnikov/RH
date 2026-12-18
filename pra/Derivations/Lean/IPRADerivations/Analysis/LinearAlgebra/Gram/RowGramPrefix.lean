import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramPivotOrder

/-! The fraction-free projection of one more column leaves every earlier
residual column unchanged. Thus one elimination table suffices for both
the full Gram determinant and its leading principal minor. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalar_det_congr scalarCellsEqual scalarRowEqual)
open TerminalRowGramPivot (pivot_right_map_tail_at)
open TerminalRowGramPivotBlock (pivotedColumns tail_columns_at)
open TerminalRowGramPivotDeterminant (residualColumns subst_residualColumns)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowWeightedGram (weightedGram weighted_gram_at weightedAdjoint weighted_adjoint_at
  subst_weightedGram subst_weightedAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residual (w : PTm 2) (A b k x t j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (residualColumns w A b k x) t j ≐
      cell (residualColumns w A b (succ k) x) t j := by
  have more := Order.lt_succ_of_le (le_of_lt hj)
  have same (i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ k)) :
      Γ ⊢[PRAAx] cell (weightedGram w A b (succ k) x) zero i ≐
        cell (weightedGram w A b (succ (succ k)) x) zero i :=
    (weighted_gram_at w A b _ x (Order.lt_succ_of_le (zero_le _)) hi).eqTrans
      (weighted_gram_at w A b _ x (Order.lt_succ_of_le (zero_le _))
        (Order.lt_succ_of_le (le_of_lt hi))).eqSymm
  have d := same zero (Order.lt_succ_of_le (zero_le _))
  have u := same (succ j) (Order.lt_succ_of_le hj)
  have v : Γ ⊢[PRAAx] qnegative (cell (weightedGram w A b (succ k) x) zero (succ j)) ≐
      qnegative (cell (weightedGram w A b (succ (succ k)) x) zero (succ j)) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [u] using [subst_qnegative]
  have left := (tail_columns_at (pivotedColumns w A b k x) b k t j ht hj).eqTrans
    (pivot_right_map_tail_at (weightedGram w A b (succ k) x) A b k t j ht hj)
  have right := (tail_columns_at (pivotedColumns w A b (succ k) x) b (succ k) t j ht more).eqTrans
    (pivot_right_map_tail_at (weightedGram w A b (succ (succ k)) x) A b (succ k) t j ht more)
  exact left.eqTrans ((qadd_congr (qmul_congr d (.eqRefl _)) (qmul_congr v (.eqRefl _))).eqTrans right.eqSymm)

theorem cell_eq (w : PTm 2) (A b k x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (residualColumns w A b k x) b k x) i j ≐
      cell (weightedGram w (residualColumns w A b (succ k) x) b k x) i j := by
  let S := residualColumns w A b k x
  let T := residualColumns w A b (succ k) x
  refine (right_map_cell (weightedAdjoint w S b k x) S k b k i j hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell (weightedAdjoint w T b k x) T k b k i j hi hj).eqSymm)
  apply GaussianRationalFiniteSum.sum_congr_bounded scalarBody scalarBody b
    (scalarData (weightedAdjoint w S b k x) S i j) (scalarData (weightedAdjoint w T b k x) T i j)
  dsimp only [S,T]
  ipra_enter [ht] with [hi,hj] using [subst_scalarData,subst_weightedAdjoint,subst_residualColumns]
  ipra_scope t sh Δ shifting [A,b,k,x,i,j]
  have left := (weighted_adjoint_at w (residualColumns w A' b' k' x') b' k' x' hi ht).eqTrans
    ((qmul_congr (.eqRefl _) (point_congr (residual w A' b' k' x' t i' ht hi))).eqTrans
      (weighted_adjoint_at w (residualColumns w A' b' (succ k') x') b' k' x' hi ht).eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr left (residual w A' b' k' x' t j' ht hj)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem determinant (w : PTm 2) (A b k x : PTm n) :
    Γ ⊢[PRAAx] determinantValue w (residualColumns w A b k x) b k x ≐
      determinantValue w (residualColumns w A b (succ k) x) b k x := by
  apply congrFst
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] using [subst_valueEqual,subst_cell,subst_weightedGram,subst_residualColumns]
  exact value_equal_of_code (cell_eq w _ _ _ _ _ _ hi hj)

#print axioms determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramPrefix

namespace LeanProofs.IPRA.Analysis.RowGramPrefix

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramPrefix
  (residual cell_eq determinant)

end LeanProofs.IPRA.Analysis.RowGramPrefix
