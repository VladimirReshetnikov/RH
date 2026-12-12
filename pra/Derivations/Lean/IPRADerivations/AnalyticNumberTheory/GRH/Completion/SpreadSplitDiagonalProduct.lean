import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonal

/-! Compute multiplication on either side of the diagonal.
Both formulas put the scalar first so that an intertwining
identity can be read directly as an equality of residues. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

theorem diagonal_row (p N s r k a l u i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (rowValue p N (diagonal p N s r k a) l u i) p ≐
      rem (weight r k a i * digit p u i) p := by
  have e := (sum_delta vectorDigit (x := pairT p u) hi).eqTrans (coordinates_at _ _ _)
  refine Prf.eqTrans ?_ (congrAp2 remF
    ((sum_scale (dB vectorDigit) N (weight r k a i) (pairT i (pairT p u))).eqTrans
      (congrMul (.eqRefl _) e)) (.eqRefl _))
  unfold rowValue
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hj] with [hp,hl,hi] using [subst_rowData,subst_diagonal,subst_weight]
  ipra_rw [mB_at,delta_at,coordinates_at,factor_at,diag_cell _ _ _ _ _ _ _ _ _ hp hl hi hj]
    using [subst_inst2,subst_digit,subst_cell,subst_diagonal,subst_weight]
  have pos := Common.pos_of_two_le hp
  exact (rem_mul_congr pos (rem_rem' _ pos) (.eqRefl _)).eqTrans
    (congrAp2 remF (mul_assoc _ _ _) (.eqRefl _))

theorem left_product (p N s r k a w l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N (product p N s (diagonal p N s r k a) w) l i j ≐
      rem (weight r k a i * cell p N w l i j) p :=
  (product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans
    ((diagonal_row _ _ _ _ _ _ _ _ _ hp hl hi).eqTrans
      (congrAp2 remF (congrMul (.eqRefl _) (column_digit _ _ _ _ _ _ hp hi)) (.eqRefl _)))

theorem right_product (p N s r k a w l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N (product p N s w (diagonal p N s r k a)) l i j ≐
      rem (weight r k a j * cell p N w l i j) p := by
  refine (product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans ?_
  ipra_rw [diag_column _ _ _ _ _ _ _ _ hp hl hj] using [subst_rowValue]
  exact (scale_row _ _ _ _ _ _ _ hp).eqTrans
    (congrAp2 remF (congrMul (.eqRefl _) (unit_row _ _ _ _ _ _ hp hj)) (.eqRefl _))

#print axioms diagonal_row
#print axioms left_product
#print axioms right_product

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
