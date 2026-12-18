import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramPrefix
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramHadamardReal

/-! Cancel a common leading pivot of two successive principal minors.
The upper bound retains the previous determinant, with no new charge
for its columns. The zero pivot case needs no division. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramPivot

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNormOrder (zero_lower_of_nonnegative)
open GaussianPositiveRealArithmetic (sign numerator natural_representation sign_multiply)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalEq rationalLE rationalLE_congr eq_le transitive denominator_positive)
open RationalArithmetic (multiply multiply_monotone value_equality)
open RationalGaussianEmbedding (scalarZero scalar_zero_represents embed_equal embed_zero)
open RationalScalarPowerGaussianEmbedding (power power_succ)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalHadamardScalar (cancel_positive_rational_factor rational_power_representation rational_power_square)
open TerminalRowGramDiagonal (diagonalValue diagonal_value_nonnegative weighted_gram_diagonal_value)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramPivotDeterminant (residualColumns)
open TerminalRowGramPivotOrder (determinantValue residual_diagonal_order residual_determinant_rational_eq)
open TerminalRowGramZeroPivot (zero_pivot_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sign_det (w : PTm 2) (A b k x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] sign (determinantValue w A b k x) :=
  nonnegative_of_lower (natCode zero) _ (natCode_nonnegative zero)
    (weighted_gram_real_nonnegative w A b k x hb).andE₂

theorem sign_diag (w : PTm 2) (A b x i : PTm n) :
    Γ ⊢[PRAAx] sign (diagonalValue w A b x i) :=
  nonnegative_of_lower (natCode zero) _ (natCode_nonnegative zero)
    (diagonal_value_nonnegative w A b x i)

private theorem reorder (d k D L : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply (power d (two*k)) D) (multiply (multiply d d) L) ≐
      multiply (power d (two*succ k)) (multiply D L) := by
  let C := power d (two*k)
  let S := multiply d d
  have next : Γ ⊢[PRAAx] power d (two*succ k) ≐ multiply C S :=
    (rational_power_square d (succ k)).eqSymm.eqTrans
      ((power_succ S k).eqTrans (multiply_congr (rational_power_square d k) (.eqRefl _)))
  have middle := (multiply_associative (Γ := Γ) D S L).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative D S) (.eqRefl L)).eqTrans (multiply_associative S D L))
  exact (multiply_associative C D _).eqTrans ((multiply_congr (.eqRefl C) middle).eqTrans
    ((multiply_associative C S _).eqSymm.eqTrans (multiply_congr next.eqSymm (.eqRefl _))))

private theorem positive (d k D E R S L : PTm n)
    (hd : Γ ⊢[PRAAx] lt (numeratorOf d).neg (numeratorOf d).pos)
    (hl : Γ ⊢[PRAAx] sign L)
    (lower : Γ ⊢[PRAAx] rationalEq (multiply (power d (two*k)) D) (multiply d R))
    (upper : Γ ⊢[PRAAx] rationalEq (multiply (power d (two*succ k)) E) (multiply d S))
    (h : Γ ⊢[PRAAx] rationalLE S (multiply R (multiply (multiply d d) L))) :
    Γ ⊢[PRAAx] rationalLE E (multiply D L) := by
  let K := two*succ k
  let X := multiply (multiply d d) L
  have hd' : Γ ⊢[PRAAx] sign d := le_of_lt hd
  have hx := sign_multiply _ _ (sign_multiply _ _ hd' hd') hl
  have left := transitive (eq_le upper)
    (rationalLE_congr (.eqRefl _) (multiply_associative d R X).eqSymm (multiply_monotone d _ _ hd' h))
  have right := RationalAlgebra.multiply_monotone_right _ _ X hx (eq_le lower.eqSymm)
  have scaled := transitive left (rationalLE_congr (.eqRefl _) (reorder d k D L) right)
  exact cancel_positive_rational_factor (power d K) E (multiply D L) _ _
    (pw_one_le (Common.one_le_monus_of_lt _ _ hd) K) (pw_one_le (denominator_positive d) K)
    (rational_power_representation d _ _ _ (natural_representation d hd')) scaled

private theorem zero_value (d : PTm n) (eq : Γ ⊢[PRAAx] (numeratorOf d).neg ≐ (numeratorOf d).pos) :
    Γ ⊢[PRAAx] rationalEq d scalarZero := by
  apply value_equality
  have z := ZT.toZ_eq (scalar_zero_represents (Γ := Γ) (denominatorOf d))
  have h := natEq eq
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat] at z ⊢
  simp only [ZT.toZ] at z ⊢
  ipra_simps
  linear_combination -Groth.ι (Q.mk Γ (denominatorOf (scalarZero : PTm n)))*h + z

def extendsBy (w : PTm 2) (A b k x : PTm n) :=
  rationalLE (determinantValue w A b (succ k) x)
    (multiply (determinantValue w A b k x) (diagonalValue w A b x k))

ipra_subst extendsBy

theorem step (w : PTm 2) (A b k x : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ih : Γ ⊢[PRAAx] extendsBy w (residualColumns w A b (succ k) x) b k x) :
    Γ ⊢[PRAAx] extendsBy w A b (succ k) x := by
  let d := diagonalValue w A b x zero
  let B := residualColumns w A b (succ k) x
  let R := determinantValue w B b k x
  let L := diagonalValue w A b x (succ k)
  have hl := sign_diag (Γ := Γ) w A b x (succ k)
  have hR := sign_det w B b k x hb
  have bound := transitive ih (multiply_monotone R _ _ hR
    (residual_diagonal_order w A b (succ k) x k (le_refl _)))
  have lower := residual_determinant_rational_eq (Γ := Γ) w A b k x
  have shift := TerminalGramPrefix.determinant (Γ := Γ) w A b k x
  have lower' := RationalArgmin.rationalEq_congr (.eqRefl _) (multiply_congr (.eqRefl d) shift) lower
  have upper := residual_determinant_rational_eq (Γ := Γ) w A b (succ k) x
  refine .orE (lt_or_eq_of_le (sign_diag w A b x zero)) ?_ ?_
  · exact positive d k _ _ R _ L Prf.hyp0 hl.wk lower'.wk upper.wk bound.wk
  · have read := weighted_gram_diagonal_value (Γ := Γ) w A b (succ (succ k)) x zero
      (Order.lt_succ_of_le (zero_le _))
    have pivot := read.wk.eqTrans ((embed_equal _ _ (zero_value d Prf.hyp0)).eqTrans embed_zero)
    have vanishes := (congrFst (zero_pivot_determinant w A b (succ k) x pivot)).eqTrans
      RationalGaussianRealPart.real_zero
    exact rationalLE_congr vanishes.eqSymm (.eqRefl _) (zero_lower_of_nonnegative _
      (sign_multiply _ _ (sign_det w A b (succ k) x hb.wk) hl.wk))

#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramPivot

namespace LeanProofs.IPRA.Analysis.RowGramPivotStep

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGramPivot
  (sign_det sign_diag extendsBy subst_extendsBy step)

end LeanProofs.IPRA.Analysis.RowGramPivotStep
