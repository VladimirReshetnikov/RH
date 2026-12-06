import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamardStep

/-! # The fraction-free Gram pivot with a separate tail bound

The cleared residual determinant bound can use any nonnegative
rational tail product. A positive pivot cancels its known power; a
zero pivot makes the original determinant zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramProductPivot

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalRowGramPivotOrder (determinantValue residual_determinant_rational_eq)
open TerminalRowGramPivotDeterminant (residualColumns)
open TerminalRowGramDiagonal (diagonalValue diagonal_value_nonnegative weighted_gram_diagonal_value)
open TerminalRowGramZeroPivot (zero_pivot_determinant)
open TerminalHadamardScalar (cancel_positive_rational_factor rational_power_representation)
open GaussianPositiveRealArithmetic (sign numerator natural_representation sign_multiply)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open GaussianRationalL1 (nonnegative_of_lower)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalGaussianEmbedding (embed_equal embed_zero scalarZero scalar_zero_represents)
open RationalArithmetic (multiply multiply_monotone value_equality)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr multiply_monotone_right)
open RationalArgmin (rationalEq rationalLE rationalLE_congr eq_le transitive denominator_positive)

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

private theorem nonnegative_value (q : PTm n) (h : Γ ⊢[PRAAx] sign q) :
    Γ ⊢[PRAAx] rationalLE scalarZero q :=
  GaussianRationalMetric.comparison_of_cleared _ _ zero _ one _ (le_refl one) (denominator_positive _)
    (scalar_zero_represents one) (natural_representation q h)
    (le_congr (mul_zero _).eqSymm (Common.mul_one_right _).eqSymm (zero_le _))

private theorem positive_pivot_product (d L D R k P : PTm n)
    (hp : Γ ⊢[PRAAx] lt (numeratorOf d).neg (numeratorOf d).pos)
    (hP : Γ ⊢[PRAAx] sign P) (hcap : Γ ⊢[PRAAx] rationalLE d L)
    (heq : Γ ⊢[PRAAx] rationalEq (multiply (power d (two*k)) D) (multiply d R))
    (hTail : Γ ⊢[PRAAx] rationalLE R (multiply (power d (two*k)) P)) :
    Γ ⊢[PRAAx] rationalLE D (multiply L P) := by
  let c := power d (two*k)
  have hSign : Γ ⊢[PRAAx] sign d := le_of_lt hp
  have reorder : Γ ⊢[PRAAx] multiply d (multiply c P) ≐ multiply c (multiply d P) :=
    (multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))
  have scaled := transitive (eq_le heq)
    (rationalLE_congr (.eqRefl _) reorder (multiply_monotone d _ _ hSign hTail))
  have hNum : Γ ⊢[PRAAx] le one (numerator d) := Common.one_le_monus_of_lt _ _ hp
  have canceled := cancel_positive_rational_factor c D (multiply d P)
    (pw (numerator d) (two*k)) (pw (denominatorOf d) (two*k))
    (pw_one_le hNum _) (pw_one_le (denominator_positive d) _)
    (rational_power_representation d _ _ _ (natural_representation d hSign)) scaled
  exact transitive canceled (multiply_monotone_right d L P hP hcap)

/-- Apply one pivot to a head cap and an independent product of
remaining caps. The residual table and pivot stay the actual ones. -/
theorem weighted_gram_product_pivot (w : PTm 2) (A b k x L P : PTm n)
    (hP : Γ ⊢[PRAAx] sign P)
    (hcap : Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x zero) L)
    (hTail : let d := diagonalValue w A b x zero
      Γ ⊢[PRAAx] rationalLE (determinantValue w (residualColumns w A b k x) b k x)
        (multiply (power d (two*k)) P)) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b (succ k) x) (multiply L P) := by
  let d := diagonalValue w A b x zero
  have nonnegative := diagonal_value_nonnegative (Γ := Γ) w A b x zero
  have hSign := nonnegative_of_lower (natCode zero) d (natCode_nonnegative zero) nonnegative
  have capSign := nonnegative_of_lower d L hSign hcap
  refine .orE (lt_or_eq_of_le hSign) ?_ ?_
  · exact positive_pivot_product d L _ _ k P Prf.hyp0 hP.wk hcap.wk
      (residual_determinant_rational_eq w A b k x).wk hTail.wk
  · have read := weighted_gram_diagonal_value (Γ := Γ) w A b (succ k) x zero
      (Order.lt_succ_of_le (zero_le k))
    have zeroPivot := read.wk.eqTrans ((embed_equal _ _ (value_zero d Prf.hyp0)).eqTrans embed_zero)
    have zeroDet := (congrFst (zero_pivot_determinant w A b k x zeroPivot)).eqTrans
      RationalGaussianRealPart.real_zero
    exact rationalLE_congr zeroDet.eqSymm (.eqRefl _) (nonnegative_value _ (sign_multiply _ _ capSign.wk hP.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramProductPivot
