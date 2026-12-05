import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramPivot
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramProjection
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues

/-!
# The first row and diagonal of the pivoted Gram matrix

The determinant-scaled right map and the weighted projection identities now
refer to the same literal Gram cells. The remaining columns are the actual
cleared residuals and the pivot is orthogonal to each of them.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotBlock

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramPivot (pivotChange subst_pivotChange pivot_right_map_first_at pivot_right_map_tail_at)
open TerminalRowGramProjection (dot subst_dot dot_body_at leftColumn rightColumn gramWeight
  gram_weight_at left_column_at right_column_at withParameter with_parameter_at
  columnCombination column_combination_at originalResidualData original_weighted_gram_entry
  original_weighted_projection_orthogonal dot_conjugate
  original_weighted_projection_squared_norm)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianRationalConjugation (point point_mul point_add point_zero point_canonical point_congr)
open GaussianRationalSyntheticDivision (qmul_congr qzero_add)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original first-pivot map applied to the literal original row table. -/
def pivotedColumns (w : PTm 2) (A b k x : PTm n) : PTm n :=
  rightMap A (pivotChange (weightedGram w A b (succ k) x) (succ k)) b (succ k) (succ k)

ipra_subst pivotedColumns [subst_rightMap, subst_pivotChange, subst_weightedGram]

private def pivotColumn (residual : Bool) (j : PTm n) : PTm n := if residual then succ j else zero

private theorem subst_pivotColumn {m : ℕ} (σ : Fin n → PTm m) (p : Bool) (j : PTm n) :
    Syn.subst σ (pivotColumn p j) = pivotColumn p (Syn.subst σ j) := by
  cases p <;> simp only [pivotColumn, Bool.false_eq_true, ite_false, ite_true, PTm.subst_succ, PTm.subst_zero]

private theorem pivot_column_lt (residual : Bool) {j k : PTm n} (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] lt (pivotColumn residual j) (succ k) := by
  cases residual
  · exact Order.lt_succ_of_le (zero_le k)
  · exact Order.lt_succ_of_le hj

private def projectionStream (residual : Bool) : PTm 2 :=
  if residual then columnCombination rightColumn leftColumn else withParameter (withParameter leftColumn)

private def projectionValue (residual : Bool) (G A j r : PTm n) : PTm n :=
  if residual then
    qadd (qmul (cell G zero zero) (cell A r (succ j))) (qmul (qnegative (cell G zero (succ j))) (cell A r zero))
  else cell A r zero

private theorem projection_stream_at (residual : Bool) (w : PTm 2) (A b N x j r : PTm n) :
    Γ ⊢[PRAAx] inst2 (projectionStream residual) r (originalResidualData w A b N x zero (succ j)) ≐
      projectionValue residual (weightedGram w A b N x) A j r := by
  let G := weightedGram w A b N x
  let d := cell G zero zero
  let a := qnegative (cell G zero (succ j))
  let z := pairT A (pairT x (pairT zero (succ j)))
  cases residual
  · exact (with_parameter_at (withParameter leftColumn) r d (pairT a z)).eqTrans
      ((with_parameter_at leftColumn r a z).eqTrans (left_column_at A x zero (succ j) r))
  · exact (column_combination_at rightColumn leftColumn r d a z).eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr
        (qmul_congr (.eqRefl _) (right_column_at A x zero (succ j) r))
        (qmul_congr (.eqRefl _) (left_column_at A x zero (succ j) r)))

private theorem point_recode (a : PTm n) : Γ ⊢[PRAAx] point (recode a) ≐ point a :=
  (point_add qzero a).eqTrans ((GaussianRationalSyntheticDivision.qadd_congr point_zero (.eqRefl _)).eqTrans
    (qzero_add _ (point_canonical _)))

private theorem transformed_column_point (residual : Bool) (w : PTm 2) (A b k x j r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] point (cell (pivotedColumns w A b k x) r (pivotColumn residual j)) ≐
      point (projectionValue residual (weightedGram w A b (succ k) x) A j r) := by
  let G := weightedGram w A b (succ k) x
  cases residual
  · exact (point_congr (pivot_right_map_first_at G A b k r hr)).eqTrans (point_recode _)
  · exact point_congr (pivot_right_map_tail_at G A b k r j hr hj)

private theorem transformed_column_mul (residual : Bool) (w : PTm 2) (A b k x j r q : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] qmul q (cell (pivotedColumns w A b k x) r (pivotColumn residual j)) ≐
      qmul q (projectionValue residual (weightedGram w A b (succ k) x) A j r) := by
  let G := weightedGram w A b (succ k) x
  cases residual
  · exact (qmul_congr (.eqRefl _) (pivot_right_map_first_at G A b k r hr)).eqTrans (qmul_recode_right _ _)
  · exact qmul_congr (.eqRefl _) (pivot_right_map_tail_at G A b k r j hr hj)

set_option maxHeartbeats 1000000 in
private theorem pivot_gram_entry (p q : Bool) (w : PTm 2) (A b k x j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x)
      (pivotColumn p j) (pivotColumn q j) ≐
      dot (withParameter (withParameter (gramWeight w))) (projectionStream p) (projectionStream q) b
        (originalResidualData w A b (succ k) x zero (succ j)) := by
  let B := pivotedColumns w A b k x
  let u := pivotColumn p j
  let v := pivotColumn q j
  have hj' := hj.shift
  refine (original_weighted_gram_entry w B b (succ k) x (pivot_column_lt p hj) (pivot_column_lt q hj)).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ b (pairT B (pairT x (pairT u v))) _ (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift, u, v, B, subst_pivotColumn, originalResidualData, dot_body_at] at hj' ⊢
  refine (qmul_congr (qmul_congr ?_
    ((point_congr (left_column_at _ _ _ _ (var 0))).eqTrans
      ((transformed_column_point p w _ _ _ _ _ (var 0) hj'.wk Prf.hyp0).eqTrans
        (point_congr (projection_stream_at p w _ _ _ _ _ (var 0))).eqSymm)))
    (right_column_at _ _ _ _ (var 0))).eqTrans
    ((transformed_column_mul q w _ _ _ _ _ (var 0) _ hj'.wk Prf.hyp0).eqTrans
      (qmul_congr (.eqRefl _) (projection_stream_at q w _ _ _ _ _ (var 0)).eqSymm))
  ipra_congr (naturalPoint (var 0) : PTm 1) with
    [(gram_weight_at w _ _ _ _ (var 0)).eqTrans
      ((with_parameter_at (withParameter (gramWeight w)) (var 0) _ _).eqTrans
        ((with_parameter_at (gramWeight w) (var 0) _ _).eqTrans (gram_weight_at w _ _ _ _ (var 0)))).eqSymm]
    using [subst_naturalPoint]

/-- The actual first pivoted Gram row vanishes away from the original pivot. -/
theorem pivot_gram_first_row_zero (w : PTm 2) (A b k x j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x) zero (succ j) ≐ qzero :=
  (pivot_gram_entry false true w A b k x j hj).eqTrans
    (original_weighted_projection_orthogonal w A b (succ k) x zero (succ j)
      (Order.lt_succ_of_le (zero_le k)) (Order.lt_succ_of_le hj))

/-- The original first pivoted Gram column vanishes away from its own row. -/
theorem pivot_gram_first_column_zero (w : PTm 2) (A b k x j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x) (succ j) zero ≐ qzero := by
  let data := originalResidualData w A b (succ k) x zero (succ j)
  let weight := withParameter (withParameter (gramWeight w))
  have zero := original_weighted_projection_orthogonal (Γ := Γ) w A b (succ k) x zero (succ j)
    (Order.lt_succ_of_le (zero_le k)) (Order.lt_succ_of_le hj)
  exact (pivot_gram_entry true false w A b k x j hj).eqTrans
    ((dot_conjugate weight (projectionStream false) (projectionStream true) b data).eqSymm.eqTrans
      ((point_congr zero).eqTrans point_zero))

/-- The squared norm of the actual residual column obeys the cleared projection identity. -/
theorem pivot_gram_tail_diagonal (w : PTm 2) (A b k x j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    let G := weightedGram w A b (succ k) x
    let d := cell G zero zero
    let a := cell G zero (succ j)
    let q := cell G (succ j) (succ j)
    Γ ⊢[PRAAx] qadd
      (cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x) (succ j) (succ j))
      (qmul (qmul (point a) a) d) ≐ qmul (qmul d d) q :=
  (GaussianRationalSyntheticDivision.qadd_congr (pivot_gram_entry true true w A b k x j hj) (.eqRefl _)).eqTrans
    (original_weighted_projection_squared_norm w A b (succ k) x zero (succ j)
      (Order.lt_succ_of_le (zero_le k)) (Order.lt_succ_of_le hj))

/-- The pivoted first Gram diagonal is unchanged, including for a single original column. -/
theorem pivot_gram_first_diagonal (w : PTm 2) (A b k x : PTm n) :
    Γ ⊢[PRAAx] cell (weightedGram w (pivotedColumns w A b k x) b (succ k) x) zero zero ≐
      cell (weightedGram w A b (succ k) x) zero zero := by
  let B := pivotedColumns w A b k x
  have hN := Order.lt_succ_of_le (Γ := Γ) (zero_le k)
  refine (original_weighted_gram_entry w B b (succ k) x hN hN).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ b _ _ (.allI (.impI ?_))).eqTrans
    (original_weighted_gram_entry w A b (succ k) x hN hN).eqSymm
  simp [B, Syn.shift, dot_body_at]
  refine (fun row => (qmul_congr (qmul_congr ?_
    ((point_congr ((left_column_at _ _ _ _ (var 0)).eqTrans row)).eqTrans
      ((point_recode _).eqTrans (point_congr (left_column_at _ _ _ _ (var 0)).eqSymm))))
    ((right_column_at _ _ _ _ (var 0)).eqTrans row)).eqTrans
    ((qmul_recode_right _ (cell _ (var 0) zero)).eqTrans
      (qmul_congr (.eqRefl _) (right_column_at _ _ _ _ (var 0)).eqSymm)))
    (pivot_right_map_first_at (weightedGram w _ _ (succ _) _) _ _ _ (var 0) Prf.hyp0)
  ipra_congr (naturalPoint (var 0) : PTm 1) with
    [(gram_weight_at w _ _ _ _ (var 0)).eqTrans (gram_weight_at w _ _ _ _ (var 0)).eqSymm]
    using [subst_naturalPoint]

private def tailBody : PTm 3 := cell (var 2) (var 0) (succ (var 1))

/-- The rectangular table of residual columns after dropping the first column. -/
def tailColumns (B b k : PTm n) : PTm n := table tailBody b k B

ipra_subst tailColumns [subst_table]

theorem tail_columns_at (B b k r j : PTm n) (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (tailColumns B b k) r j ≐ cell B r (succ j) := by
  simpa only [tailColumns, tailBody, subst_cell, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using table_lookup tailBody b k B r j hr hj

/-- The actual Gram of the remaining row table is the positive-index block of the original Gram. -/
theorem tail_weighted_gram_at (w : PTm 2) (B b k x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (weightedGram w (tailColumns B b k) b k x) i j ≐
      cell (weightedGram w B b (succ k) x) (succ i) (succ j) := by
  let H := tailColumns B b k
  have hi' := hi.shift; have hj' := hj.shift
  refine (original_weighted_gram_entry w H b k x hi hj).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ b _ _ (.allI (.impI ?_))).eqTrans
    (original_weighted_gram_entry w B b (succ k) x (Order.lt_succ_of_le hi) (Order.lt_succ_of_le hj)).eqSymm
  simp [Fm.shift, Syn.shift, H, dot_body_at] at hi' hj' ⊢
  refine qmul_congr (qmul_congr ?_
    (point_congr ((left_column_at _ _ _ _ (var 0)).eqTrans
      ((tail_columns_at _ _ _ (var 0) _ Prf.hyp0 hi'.wk).eqTrans (left_column_at _ _ _ _ (var 0)).eqSymm))))
    ((right_column_at _ _ _ _ (var 0)).eqTrans
      ((tail_columns_at _ _ _ (var 0) _ Prf.hyp0 hj'.wk).eqTrans (right_column_at _ _ _ _ (var 0)).eqSymm))
  ipra_congr (naturalPoint (var 0) : PTm 1) with
    [(gram_weight_at w _ _ _ _ (var 0)).eqTrans (gram_weight_at w _ _ _ _ (var 0)).eqSymm]
    using [subst_naturalPoint]


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotBlock
