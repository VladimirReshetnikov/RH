import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexStacks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScalarDotSupport
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalGraphEvaluation

/-! # Mixed changes on the two polynomial stacks

On the first k columns the basis product reduces to a dot product
of length k. On any later column only the diagonal term survives.
The same stored polynomial table works on either side of the pairing.
The left coordinate matrix is transposed because it acts on the adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_dot_prefix scalar_dot_single)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open RationalArithmetic (select_one select_zero)
open RationalConstantMatrix (padded_at buffer_evaluation)
open RationalGaussianEmbedding (embed embed_congr)
open RationalGraphColumns (change_evaluation change_evaluation_transpose)
open TerminalCrossPolynomial (value)
open TerminalCrossStack (stack adjoint at_stack at_adjoint)
open TerminalIndexSplit (tableAt leftChange rightChange rect)
open TerminalIndexedMatrix (sameRow get)
open TerminalWeightedCount (short long)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem main_cell (B X k l d z i j : PTm n)
    (hk : Γ ⊢[PRAAx] le k l) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (tableAt (basis (RationalConstantMatrix.padded B k d) k d X l) l d z) i j ≐
      embed (cell B i j) := by
  have e := get (selected (RationalConstantMatrix.padded B k d) k d X l hk) hi hj
  exact (read_basis _ _ _ _ _ _ (lt_of_lt_of_le hi hk) (lt_of_lt_of_le hj hk)).eqTrans
    ((TerminalCrossPolynomial.congr (e.eqTrans (padded_at _ _ _ _ _ hi hj))).eqTrans (buffer_evaluation _ _ _))

private theorem off_row (B X k l d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l)
    (low : Γ ⊢[PRAAx] le k i) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (tableAt (basis B k d X l) l d z) i j ≐ qzero := by
  have e := (read B k d X l i j hi hj).eqTrans ((select_zero _ _ _ (long _ _ low)).eqTrans
    (select_zero _ _ _ (eqb_of_ne ne)))
  exact (read_basis _ _ _ _ _ _ hi hj).eqTrans ((TerminalCrossPolynomial.congr e).eqTrans
    (TerminalCrossPolynomial.empty _ _))

private theorem off_column (B X k l d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l)
    (low : Γ ⊢[PRAAx] le k j) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (tableAt (basis B k d X l) l d z) i j ≐ qzero := by
  ipra_cases (lt_or_le i k) as [small,big] with [hi,hj,low,ne]
  · have e := (read B k d X l i j hi hj).eqTrans ((select_one _ _ _ (short _ _ small)).eqTrans
      (select_zero _ _ _ (long _ _ low)))
    exact (read_basis _ _ _ _ _ _ hi hj).eqTrans ((TerminalCrossPolynomial.congr e).eqTrans
      (TerminalCrossPolynomial.empty _ _))
  · exact off_row _ _ _ _ _ _ _ _ hi hj big ne

private theorem aux_cell (B X k l d z i : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (low : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] cell (tableAt (basis B k d X l) l d z) i i ≐ value X d z :=
  (read_basis _ _ _ _ _ _ hi hi).eqTrans (TerminalCrossPolynomial.congr (diagonal _ _ _ _ _ _ hi low))

private theorem mixed_right_dot (A B X h k l d z t i : PTm n)
    (hk : Γ ⊢[PRAAx] le k l) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l) :
    Γ ⊢[PRAAx] scalarDot (stack false (pad A d h l) (d+d) h l z)
      (tableAt (basis (RationalConstantMatrix.padded B k d) k d X l) l d z) l t i ≐
      value (cell (mixed A B X h k l d) t i) (d+d) z := by
  ipra_cases (lt_or_le i k) as [small,big] with [hk,ht,hi]
  · have e := (TerminalCrossPolynomial.congr (z := z) (d := d+d)
      (mixed_short A B X h k l d t i ht small hk)).eqTrans (padded _ _ _ _ _ _ _ ht small)
    refine (scalar_dot_prefix _ _ _ _ _ _ hk ?_).eqTrans
      ((change_evaluation _ _ _ _ _ _ _ _ _ _ _ ht small ?_).eqSymm.eqTrans e.eqSymm)
    · ipra_enter [hj,low] with [hi,small]
      have ne := Order.ne_symm (Common.ne_of_lt (lt_of_lt_of_le small low))
      exact (qmul_congr (.eqRefl _) (off_row _ _ _ _ _ _ _ _ hj hi low ne)).eqTrans (qmul_zero_right _)
    · ipra_enter [hj] with [ht,small,hk]
      exact .andI (read_right _ _ _ _ _ _ _ ht (lt_of_lt_of_le hj hk))
        (main_cell _ _ _ _ _ _ _ _ hk hj small)
  · refine (scalar_dot_single _ _ _ _ _ _ hi ?_).eqTrans ?_
    · ipra_enter [hj,ne] with [hi,big]
      exact (qmul_congr (.eqRefl _) (off_column _ _ _ _ _ _ _ _ hj hi big ne)).eqTrans (qmul_zero_right _)
    · exact (qmul_congr (read_right _ _ _ _ _ _ _ ht hi) (aux_cell _ _ _ _ _ _ _ hi big)).eqTrans
        ((TerminalCrossPolynomial.congr (mixed_long _ _ _ _ _ _ _ _ _ ht hi big)).eqTrans
          (TerminalCrossPolynomial.mul _ _ _ _ _)).eqSymm

private theorem mixed_left_dot (A B X h k l d z t i : PTm n)
    (hk : Γ ⊢[PRAAx] le k l) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l) :
    Γ ⊢[PRAAx] scalarDot (tableAt (basis (RationalConstantMatrix.padded (transpose B k k) k d) k d X l) l d z)
      (adjoint (pad A d h l) (d+d) h l z) l i t ≐
      value (cell (mixed A B X h k l d) t i) (d+d) z := by
  ipra_cases (lt_or_le i k) as [small,big] with [hk,ht,hi]
  · have e := (TerminalCrossPolynomial.congr (z := z) (d := d+d)
      (mixed_short A B X h k l d t i ht small hk)).eqTrans (padded _ _ _ _ _ _ _ ht small)
    refine (scalar_dot_prefix _ _ _ _ _ _ hk ?_).eqTrans
      ((change_evaluation_transpose _ _ _ _ _ _ _ _ _ _ _ ht small ?_).eqSymm.eqTrans e.eqSymm)
    · ipra_enter [hj,low] with [hi,small]
      have ne := Common.ne_of_lt (lt_of_lt_of_le small low)
      exact (qmul_congr (off_column _ _ _ _ _ _ _ _ hi hj low ne) (.eqRefl _)).eqTrans (qmul_zero_left _)
    · ipra_enter [hj] with [ht,small,hk]
      exact .andI ((main_cell _ _ _ _ _ _ _ _ hk small hj).eqTrans (embed_congr (transpose_lookup _ _ _ _ _ small hj)))
        (read_left _ _ _ _ _ _ _ (lt_of_lt_of_le hj hk) ht)
  · refine (scalar_dot_single _ _ _ _ _ _ hi ?_).eqTrans ?_
    · ipra_enter [hj,ne] with [hi,big]
      exact (qmul_congr (off_row _ _ _ _ _ _ _ _ hi hj big (Order.ne_symm ne)) (.eqRefl _)).eqTrans
        (qmul_zero_left _)
    · exact (qmul_congr (aux_cell _ _ _ _ _ _ _ hi big) (read_left _ _ _ _ _ _ _ hi ht)).eqTrans
        ((qmul_commutative _ _).eqTrans ((TerminalCrossPolynomial.congr
          (mixed_long _ _ _ _ _ _ _ _ _ ht hi big)).eqTrans (TerminalCrossPolynomial.mul _ _ _ _ _)).eqSymm)

theorem mixed_right (A B X h k l d : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] rightChange (pad A d h l) (mixed A B X h k l d) (d+d) h l
      (basis (RationalConstantMatrix.padded B k d) k d X l) d := by
  unfold rightChange rect sameRow
  ipra_enter [ht,hi] with [hk]
  exact (right_map_cell _ _ _ _ _ _ _ ht hi).eqTrans
    ((mixed_right_dot _ _ _ _ _ _ _ _ _ _ hk ht hi).eqTrans (at_stack false _ _ _ _ _ _ _ ht hi).eqSymm)

theorem mixed_left (A B X h k l d : PTm n) (hk : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] leftChange (pad A d h l) (mixed A B X h k l d) (d+d) h l
      (basis (RationalConstantMatrix.padded (transpose B k k) k d) k d X l) d := by
  unfold leftChange rect sameRow
  ipra_enter [hi,ht] with [hk]
  exact (right_map_cell _ _ _ _ _ _ _ hi ht).eqTrans
    ((mixed_left_dot _ _ _ _ _ _ _ _ _ _ hk ht hi).eqTrans (at_adjoint _ _ _ _ _ _ _ hi ht).eqSymm)

#print axioms mixed_right
#print axioms mixed_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
