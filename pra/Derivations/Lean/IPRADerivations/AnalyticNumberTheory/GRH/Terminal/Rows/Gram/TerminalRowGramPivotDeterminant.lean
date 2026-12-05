import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalFirstBlockDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramPivotBlock

/-!
# Removing the first scalar block of the original pivoted Gram

The lower-right block is the weighted Gram of the actual residual columns,
in their original order. The exact determinant scale is retained in the
recurrence.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotDeterminant

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramPivot (original_pivot_gram_determinant)
open TerminalRowGramProjection (weighted_gram_diagonal_real)
open TerminalRowGramPivotBlock (pivotedColumns subst_pivotedColumns pivot_gram_first_row_zero
  pivot_gram_first_diagonal tailColumns subst_tailColumns tail_weighted_gram_at)
open TerminalFirstBlockDeterminant (tailTable subst_tailTable tail_lookup zeroAfterFirstColumn
  scalar_det_first_block)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_power)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalPowerAlgebra (power_add)
open GaussianRationalValueEquality (value_equal_of_code)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual cleared residual columns in the original positive-index order. -/
def residualColumns (w : PTm 2) (A b k x : PTm n) : PTm n :=
  tailColumns (pivotedColumns w A b k x) b k

ipra_subst residualColumns [subst_tailColumns, subst_pivotedColumns]

private theorem residual_gram_cells (w : PTm 2) (B b k x : PTm n) :
    Γ ⊢[PRAAx] scalarCellsEqual (tailTable (weightedGram w B b (succ k) x) k)
      (weightedGram w (tailColumns B b k) b k x) k := by
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift]
  exact value_equal_of_code ((tail_lookup _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqTrans
    (tail_weighted_gram_at w _ _ _ _ (var 1) (var 0) Prf.hyp1 Prf.hyp0).eqSymm)

/-- The pivoted determinant is its first scalar pivot times the actual residual determinant. -/
theorem pivot_gram_block_determinant (w : PTm 2) (A b k x : PTm n) :
    let N := succ k
    let d := cell (weightedGram w A b N x) zero zero
    Γ ⊢[PRAAx] scalarDet (weightedGram w (pivotedColumns w A b k x) b N x) N ≐
      qmul d (scalarDet (weightedGram w (residualColumns w A b k x) b k x) k) := by
  intro N d
  let B := pivotedColumns w A b k x
  let H := weightedGram w B b N x
  have zeros : Γ ⊢[PRAAx] zeroAfterFirstColumn H k zero :=
    .allI (.impI (by simp [H, B, N, Syn.shift]; exact pivot_gram_first_row_zero w _ _ _ _ (var 0) Prf.hyp0))
  exact (scalar_det_first_block H k zeros).eqTrans
    (qmul_congr (pivot_gram_first_diagonal w A b k x)
      (scalar_det_congr _ _ _ (residual_gram_cells w B b k x)))

/-- One exact fraction-free determinant step on the original weighted row table. -/
theorem original_weighted_gram_residual_determinant (w : PTm 2) (A b k x : PTm n) :
    let G := weightedGram w A b (succ k) x
    let d := cell G zero zero
    Γ ⊢[PRAAx] qmul (power d (k+k)) (scalarDet G (succ k)) ≐
      qmul d (scalarDet (weightedGram w (residualColumns w A b k x) b k x) k) := by
  intro G d
  have hd := weighted_gram_diagonal_real (Γ := Γ) w A b (succ k) x zero (Order.lt_succ_of_le (zero_le k))
  have pow : Γ ⊢[PRAAx] power (point d) k ≐ power d k := by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [hd, .eqRefl k] using [subst_power]
  have scale := (qmul_congr ((point_power d k).eqTrans pow) (.eqRefl _)).eqTrans (power_add d k k).eqSymm
  exact (qmul_congr scale.eqSymm (.eqRefl _)).eqTrans
    ((original_pivot_gram_determinant w A b k x).eqSymm.eqTrans (pivot_gram_block_determinant w A b k x))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotDeterminant
