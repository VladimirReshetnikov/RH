import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamardStep

/-! # A Cauchy–Schwarz inequality for actual Gram cells

The nonnegative residual diagonal pays the squared off-diagonal
entry. A positive first pivot cancels exactly, and a zero pivot gives
a zero first row by the existing Gram proof.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramSchwarz

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (sign numerator natural_representation sign_multiply)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalConjugation (point)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalMetric (qnormSq)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qzero_add)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalAlgebra (add_commutative multiply_associative multiply_congr multiply_commutative)
open RationalArgmin (rationalEq rationalLE rationalLE_congr transitive eq_le reflexive denominator_positive)
open RationalArithmetic (add multiply value_equality)
open RationalGaussianEmbedding (embed embed_add embed_congr embed_multiply embed_zero scalarZero
  scalar_zero_represents rational_equal_of_embed embed_equal)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalHadamardScalar (cancel_positive_rational_factor)
open TerminalRowGramDiagonal (diagonalValue diagonal_value_nonnegative weighted_gram_diagonal_value)
open TerminalRowGramPivotBlock (pivot_gram_tail_diagonal pivotedColumns tail_weighted_gram_at)
open TerminalRowGramPivotDeterminant (residualColumns)
open TerminalRowGramZeroPivot (zero_pivot_first_row_at)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem value_zero (d : PTm n) (h : Γ ⊢[PRAAx] (numeratorOf d).neg ≐ (numeratorOf d).pos) :
    Γ ⊢[PRAAx] rationalEq d scalarZero := by
  apply value_equality
  have z := ZT.toZ_eq (scalar_zero_represents (Γ := Γ) (denominatorOf d))
  have eq := natEq h
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at z ⊢
  simp only [ZT.toZ] at z ⊢
  ipra_simps
  linear_combination -Groth.ι (Q.mk Γ (denominatorOf (scalarZero : PTm n)))*eq + z

private theorem code_nonnegative (q : PTm n) (h : Γ ⊢[PRAAx] sign q) :
    Γ ⊢[PRAAx] rationalLE scalarZero q :=
  GaussianRationalMetric.comparison_of_cleared _ _ zero _ one _ (le_refl one) (denominator_positive _)
    (scalar_zero_represents one) (natural_representation q h)
    (le_congr (mul_zero _).eqSymm (Common.mul_one_right _).eqSymm (zero_le _))

private theorem add_zero_value (a : PTm n) : Γ ⊢[PRAAx] rationalEq a (add a (natCode zero)) := by
  apply rational_equal_of_embed
  exact ((embed_add a (natCode zero)).eqTrans ((qadd_congr (.eqRefl _) embed_zero).eqTrans
    ((GaussianRationalLinearProduct.qadd_commutative _ _).eqTrans (qzero_add _ (RationalGaussianEmbedding.embed_canonical _))))).eqSymm

/-- The squared modulus of the first row's live off-diagonal cell is
at most the product of the two actual diagonal values. -/
theorem gram_cell_schwarz (w : PTm 2) (A b k x j : PTm n) (hj : Γ ⊢[PRAAx] lt j k) :
    let G := weightedGram w A b (succ k) x
    Γ ⊢[PRAAx] rationalLE (qnormSq (cell G zero (succ j)))
      (multiply (diagonalValue w A b x zero) (diagonalValue w A b x (succ j))) := by
  intro G
  let R := residualColumns w A b k x
  let d := diagonalValue w A b x zero
  let q := diagonalValue w A b x (succ j)
  let a := cell G zero (succ j)
  let r := diagonalValue w R b x j
  let N := qnormSq a
  let loss := multiply N d
  let budget := multiply (multiply d d) q
  have live0 : Γ ⊢[PRAAx] lt zero (succ k) := Order.lt_succ_of_le (zero_le k)
  have hd := weighted_gram_diagonal_value (Γ := Γ) w A b (succ k) x zero live0
  have hq := weighted_gram_diagonal_value (Γ := Γ) w A b (succ k) x (succ j) (Order.lt_succ_of_le hj)
  have hs := (tail_weighted_gram_at (Γ := Γ) w
    (pivotedColumns w A b k x) b k x j j hj hj).eqSymm.eqTrans
      (weighted_gram_diagonal_value w R b k x j hj)
  have norm := (qmul_commutative (Γ := Γ) (point a) a).eqTrans (actual_squared_norm a)
  have lossRead : Γ ⊢[PRAAx] embed loss ≐ qmul (qmul (point a) a) (cell G zero zero) :=
    (embed_multiply _ _).eqTrans (qmul_congr norm.eqSymm hd.eqSymm)
  have budgetRead : Γ ⊢[PRAAx] qmul (qmul (cell G zero zero) (cell G zero zero)) (cell G (succ j) (succ j))
      ≐ embed budget :=
    (qmul_congr ((qmul_congr hd hd).eqTrans (embed_multiply _ _).eqSymm) hq).eqTrans (embed_multiply _ _).eqSymm
  have identity := (embed_add r loss).eqTrans ((qadd_congr hs.eqSymm lossRead).eqTrans
    ((pivot_gram_tail_diagonal w A b k x j hj).eqTrans budgetRead))
  have addR := GaussianRationalSyntheticBounds.add_monotone (Γ := Γ) loss loss (natCode zero) r
    (reflexive _) (diagonal_value_nonnegative w R b x j)
  have order : Γ ⊢[PRAAx] rationalLE loss budget :=
    transitive (eq_le (add_zero_value loss))
      (transitive addR (eq_le (rational_equal_of_embed _ _ ((embed_congr (add_commutative loss r)).eqTrans identity))))
  have dSign := nonnegative_of_lower (natCode zero) d (natCode_nonnegative zero)
    (diagonal_value_nonnegative (Γ := Γ) w A b x zero)
  have qSign := nonnegative_of_lower (natCode zero) q (natCode_nonnegative zero)
    (diagonal_value_nonnegative (Γ := Γ) w A b x (succ j))
  refine .orE (lt_or_eq_of_le dSign) ?_ ?_
  · let Δ := lt (numeratorOf d).neg (numeratorOf d).pos :: Γ
    have positive : Δ ⊢[PRAAx] le one (numerator d) := Common.one_le_monus_of_lt _ _ Prf.hyp0
    exact cancel_positive_rational_factor d N (multiply d q) _ _ positive (denominator_positive d)
      (natural_representation d dSign.wk)
      (rationalLE_congr (multiply_commutative N d) (multiply_associative d d q) order.wk)
  · have hp := hd.wk.eqTrans ((embed_equal _ _ (value_zero d Prf.hyp0)).eqTrans embed_zero)
    have ha := zero_pivot_first_row_at w A b (succ k) x (succ j) live0.wk (Order.lt_succ_of_le hj).wk hp
    let Δ := ((numeratorOf d).neg ≐ (numeratorOf d).pos) :: Γ
    have ez : Δ ⊢[PRAAx] embed N ≐ qzero := (actual_squared_norm a).eqSymm.eqTrans
      ((qmul_commutative a (point a)).eqTrans ((qmul_congr (.eqRefl _) ha).eqTrans (qmul_zero_right _)))
    exact transitive (eq_le (rational_equal_of_embed _ _ (ez.eqTrans embed_zero.eqSymm)))
      (code_nonnegative _ (sign_multiply _ _ dSign.wk qSign.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramSchwarz
