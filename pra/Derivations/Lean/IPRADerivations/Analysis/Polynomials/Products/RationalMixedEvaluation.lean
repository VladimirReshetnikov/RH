import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.Polynomials.Products.RationalMixedColumns
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScalarDotSupport
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalGraphEvaluation

/-! # Evaluating a mixed change of polynomial columns

For the first k columns the dot product restricts to the leading
block. On each remaining column only the diagonal term contributes.
Both orientations use the same polynomial table. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_dot_prefix scalar_dot_single)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianScalarDeterminant (evaluatedTable)
open RationalArithmetic (select_one select_zero)
open RationalConstantMatrix (padded_at buffer_evaluation)
open RationalGaussianEmbedding (embed embed_congr)
open RationalGraphColumns (change_evaluation change_evaluation_transpose)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialPadding (read_basis padded)
open RationalSquareComposition (get)
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (short long)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalPolynomialBasis

theorem main_cell (B X k l d z i j : PTm n)
    (hk : Γ ⊢[PRAAx] le k l) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell
      (evaluatedTable (embeddedTable (basis (RationalConstantMatrix.padded B k d) k d X l) l d) l z)
      i j ≐ embed (cell B i j) := by
  have e := get (selected (RationalConstantMatrix.padded B k d) k d X l hk) hi hj
  exact (read_basis _ _ _ _ _ _ (lt_of_lt_of_le hi hk) (lt_of_lt_of_le hj hk)).eqTrans
    ((RationalPolynomialDot.congr (e.eqTrans (padded_at _ _ _ _ _ hi hj))).eqTrans (buffer_evaluation _ _ _))

theorem off_row (B X k l d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l)
    (low : Γ ⊢[PRAAx] le k i) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (evaluatedTable (embeddedTable (basis B k d X l) l d) l z) i j ≐ qzero := by
  have e := (read B k d X l i j hi hj).eqTrans ((select_zero _ _ _ (long _ _ low)).eqTrans
    (select_zero _ _ _ (eqb_of_ne ne)))
  exact (read_basis _ _ _ _ _ _ hi hj).eqTrans ((RationalPolynomialDot.congr e).eqTrans
    (RationalPolynomialDot.empty _ _))

theorem off_column (B X k l d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j l)
    (low : Γ ⊢[PRAAx] le k j) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (evaluatedTable (embeddedTable (basis B k d X l) l d) l z) i j ≐ qzero := by
  ipra_cases (lt_or_le i k) as [small,big] with [hi,hj,low,ne]
  · have e := (read B k d X l i j hi hj).eqTrans ((select_one _ _ _ (short _ _ small)).eqTrans
      (select_zero _ _ _ (long _ _ low)))
    exact (read_basis _ _ _ _ _ _ hi hj).eqTrans ((RationalPolynomialDot.congr e).eqTrans
      (RationalPolynomialDot.empty _ _))
  · exact off_row _ _ _ _ _ _ _ _ hi hj big ne

theorem aux_cell (B X k l d z i : PTm n) (hi : Γ ⊢[PRAAx] lt i l) (low : Γ ⊢[PRAAx] le k i) :
    Γ ⊢[PRAAx] cell (evaluatedTable (embeddedTable (basis B k d X l) l d) l z) i i ≐ value X d z :=
  (read_basis _ _ _ _ _ _ hi hi).eqTrans (RationalPolynomialDot.congr (diagonal _ _ _ _ _ _ hi low))

end RationalPolynomialBasis

namespace RationalMixedColumns

open RationalPolynomialBasis (basis main_cell off_row off_column aux_cell)

theorem mixed_right_dot (A B X h k l d z t i R : PTm n)
    (hk : Γ ⊢[PRAAx] le k l) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l)
    (row : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift l) ⟶
      cell (Syn.shift R) (Syn.shift t) (var 0) ≐
        value (cell (Syn.shift A) (Syn.shift t) (var 0)) (Syn.shift d) (Syn.shift z))) :
    Γ ⊢[PRAAx] scalarDot R
      (evaluatedTable (embeddedTable (basis (RationalConstantMatrix.padded B k d) k d X l) l d) l z) l t i ≐
      value (cell (mixed A B X h k l d) t i) (d+d) z := by
  have entries := row.allOpen
  ipra_cases (lt_or_le i k) as [small,big] with [hk,ht,hi,row]
  · have e := (RationalPolynomialDot.congr (z := z) (d := d+d)
      (mixed_short A B X h k l d t i ht small hk)).eqTrans (padded _ _ _ _ _ _ _ ht small)
    refine (scalar_dot_prefix _ _ _ _ _ _ hk ?_).eqTrans
      ((change_evaluation _ _ _ _ _ _ _ _ _ _ _ ht small ?_).eqSymm.eqTrans e.eqSymm)
    · ipra_enter [hj,low] with [hi,small]
      have ne := Order.ne_symm (Common.ne_of_lt (lt_of_lt_of_le small low))
      exact (qmul_congr (.eqRefl _) (off_row _ _ _ _ _ _ _ _ hj hi low ne)).eqTrans (qmul_zero_right _)
    · ipra_enter [hj] with [small,hk]
      have rj := entries.wk.wk.impE (lt_of_lt_of_le hj hk)
      exact .andI rj
        (main_cell _ _ _ _ _ _ _ _ hk hj small)
  · refine (scalar_dot_single _ _ _ _ _ _ hi ?_).eqTrans ?_
    · ipra_enter [hj,ne] with [hi,big]
      exact (qmul_congr (.eqRefl _) (off_column _ _ _ _ _ _ _ _ hj hi big ne)).eqTrans (qmul_zero_right _)
    · ipra_specialize row at i as ri with [hi] using [subst_cell,subst_value]
      exact (qmul_congr ri (aux_cell _ _ _ _ _ _ _ hi big)).eqTrans
        ((RationalPolynomialDot.congr (mixed_long _ _ _ _ _ _ _ _ _ ht hi big)).eqTrans
          (RationalPolynomialDot.mul _ _ _ _ _)).eqSymm

theorem mixed_left_dot (A B X h k l d z t i R : PTm n)
    (hk : Γ ⊢[PRAAx] le k l) (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i l)
    (row : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift l) ⟶
      cell (Syn.shift R) (var 0) (Syn.shift t) ≐
        value (cell (Syn.shift A) (Syn.shift t) (var 0)) (Syn.shift d) (Syn.shift z))) :
    Γ ⊢[PRAAx] scalarDot
      (evaluatedTable (embeddedTable (basis (RationalConstantMatrix.padded (transpose B k k) k d) k d X l) l d) l z)
      R l i t ≐
      value (cell (mixed A B X h k l d) t i) (d+d) z := by
  have entries := row.allOpen
  ipra_cases (lt_or_le i k) as [small,big] with [hk,ht,hi,row]
  · have e := (RationalPolynomialDot.congr (z := z) (d := d+d)
      (mixed_short A B X h k l d t i ht small hk)).eqTrans (padded _ _ _ _ _ _ _ ht small)
    refine (scalar_dot_prefix _ _ _ _ _ _ hk ?_).eqTrans
      ((change_evaluation_transpose _ _ _ _ _ _ _ _ _ _ _ ht small ?_).eqSymm.eqTrans e.eqSymm)
    · ipra_enter [hj,low] with [hi,small]
      have ne := Common.ne_of_lt (lt_of_lt_of_le small low)
      exact (qmul_congr (off_column _ _ _ _ _ _ _ _ hi hj low ne) (.eqRefl _)).eqTrans (qmul_zero_left _)
    · ipra_enter [hj] with [small,hk]
      have rj := entries.wk.wk.impE (lt_of_lt_of_le hj hk)
      exact .andI ((main_cell _ _ _ _ _ _ _ _ hk small hj).eqTrans (embed_congr (transpose_lookup _ _ _ _ _ small hj)))
        rj
  · refine (scalar_dot_single _ _ _ _ _ _ hi ?_).eqTrans ?_
    · ipra_enter [hj,ne] with [hi,big]
      exact (qmul_congr (off_row _ _ _ _ _ _ _ _ hi hj big (Order.ne_symm ne)) (.eqRefl _)).eqTrans
        (qmul_zero_left _)
    · ipra_specialize row at i as ri with [hi] using [subst_cell,subst_value]
      exact (qmul_congr (aux_cell _ _ _ _ _ _ _ hi big) ri).eqTrans
        ((qmul_commutative _ _).eqTrans ((RationalPolynomialDot.congr
          (mixed_long _ _ _ _ _ _ _ _ _ ht hi big)).eqTrans (RationalPolynomialDot.mul _ _ _ _ _)).eqSymm)

#print axioms mixed_right_dot
#print axioms mixed_left_dot

end RationalMixedColumns
end LeanProofs.IPRA.Analysis
