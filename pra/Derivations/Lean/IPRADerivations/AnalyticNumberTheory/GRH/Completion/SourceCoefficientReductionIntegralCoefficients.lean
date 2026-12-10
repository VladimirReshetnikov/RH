import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionIntegerReading
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialRows
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# Every coefficient of a filling polynomial is an integer

The coefficient tables of the terminal marking search store Gaussian scalar codes. This module
proves, as object derivations for arbitrary terms in an arbitrary context, that each of these
codes has an integer value in the sense of `SourceCoefficientReductionIntegerReading.integral`:

* `integral_sum`: a Gaussian finite sum of integral terms is integral;
* `minor_coefficient_integral`: every coefficient of a polynomial minor (a signed sum over
  permutation words) is integral;
* `filling_coefficient_integral`: every coefficient of `fillingPolynomial F b d`, the product of
  the first `d` column minors, is integral. The proof is an induction on `d` over a bounded
  formula, through the degree convolution of the fold;
* `coefficient_table_integral`: every cell of `coefficientTable F b d count H` is integral;
* `coefficient_table_integer_le`: the absolute value of the integer in a cell is at most the code
  of the table.

Nothing is assumed about the list `F`, the radix or the horizon.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegralCoefficients

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell signPoint sign_even sign_odd)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeTerm degreeConvolution)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qnegative qnegative_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (singleton_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_eq)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count parity_cases)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Signum (sg)
open SourceCoefficientReductionIntegerReading
  (integerPos integerNeg integral integral_of_reading integral_zero integral_one integral_congr integral_add
    integral_mul integer_parts_le)
open SourceCoefficientReductionSignedScalar (signed signed_one signed_neg)
open TerminalDiagramRadix (entry_le_code)
open TerminalFillingPolynomialMinor
  (polynomialMinor horizon signedTermAtDegree signedBody signed_body_at signedWordsAtDegree
    computed_minor_coefficient_at_degree)
open TerminalFillingPolynomialProduct
  (fillingPolynomial fillingHorizon empty_filling_horizon filling_coefficient_succ)
open TerminalFillingPolynomialRows (coefficientTable coefficient_table_at)

open private degreeBody degree_body_at from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution
open private fold_zero from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Closure under the remaining scalar operations -/

theorem integral_neg_one : Γ ⊢[PRAAx] integral (qnegative (qone : PTm n)) :=
  integral_of_reading _ zero one ((recode_eq _ (qnegative_canonical _)).eqTrans
    ((RationalGaussianEmbedding.negative_congr signed_one.eqSymm).eqTrans (signed_neg one zero)))

theorem integral_sign (m w : PTm n) : Γ ⊢[PRAAx] integral (signPoint m w) :=
  .orE (parity_cases m w) (integral_congr (sign_even m w Prf.hyp0).eqSymm integral_one)
    (integral_congr (sign_odd m w Prf.hyp0).eqSymm integral_neg_one)

theorem integral_delta (r j : PTm n) : Γ ⊢[PRAAx] integral (delta r j) :=
  .orE (eq_or_ne r j) (integral_congr (delta_equal r j Prf.hyp0).eqSymm integral_one)
    (integral_congr (delta_unequal r j Prf.hyp0).eqSymm integral_zero)

/-- A selection between two integral codes by a sign bit is integral. -/
theorem integral_select (x a b : PTm n) (ha : Γ ⊢[PRAAx] integral a) (hb : Γ ⊢[PRAAx] integral b) :
    Γ ⊢[PRAAx] integral (RationalArithmetic.select (sg x) a b) :=
  .orE (Common.sg_zero_or_one x)
    (integral_congr (RationalArithmetic.select_zero _ a b Prf.hyp0).eqSymm ha.wk)
    (integral_congr (RationalArithmetic.select_one _ a b Prf.hyp0).eqSymm hb.wk)

/-- A Gaussian finite sum of integral terms is integral. The term hypothesis is a derivation under
the index binder. -/
theorem integral_sum (t : PTm 2) (m x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ integral (inst2 t (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] integral (GaussianRationalFiniteSum.sum t m x) := by
  ipra_qfind_upto m with (integral (GaussianRationalFiniteSum.sum t (var 0) (Syn.shift x)))
  · exact integral_congr (GaussianRationalFiniteSum.sum_zero (Γ := Γ) t x).eqSymm integral_zero
  · exact integral_congr (GaussianRationalFiniteSum.sum_succ t (var 0) _).eqSymm
      (integral_add _ _ Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0))

/-! ## The coefficients of a minor -/

theorem signed_term_integral (E b m t e : PTm n) : Γ ⊢[PRAAx] integral (signedTermAtDegree E b m t e) :=
  integral_mul _ _ (integral_sign _ _) (integral_delta _ _)

theorem signed_words_integral (E b m e : PTm n) : Γ ⊢[PRAAx] integral (signedWordsAtDegree E b m e) := by
  refine integral_sum signedBody (count m) (pairT E (pairT b (pairT m e))) (.allI (.impI ?_))
  rw [shift_pairT, shift_pairT, shift_pairT]
  exact integral_congr (signed_body_at _ _ _ _ _).eqSymm (signed_term_integral _ _ _ _ _)

/-- Every coefficient of a polynomial minor at its computed horizon is integral. -/
theorem minor_coefficient_integral (E b m e : PTm n) :
    Γ ⊢[PRAAx] integral (exponentCoefficient (polynomialMinor E b m (horizon E b m)) (m * horizon E b m) e) :=
  .orE (lt_or_le (m * horizon E b m) e)
    (integral_congr (exponent_outside _ _ _ Prf.hyp0).eqSymm integral_zero)
    (integral_congr ((exponent_inside _ _ _ Prf.hyp0).eqTrans
      (computed_minor_coefficient_at_degree E b m e Prf.hyp0)).eqSymm (signed_words_integral E b m e))

/-! ## One step of the fold -/

/-- The coefficients of the buffer `P` at the degrees up to `N` are integral. -/
def prefixIntegral (P N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (succ N)) ⟶ integral (exponentCoefficient (Syn.shift P) (Syn.shift N) (var 0)))

ipra_subst prefixIntegral [subst_up_shift']

theorem prefix_integral_at (P N i : PTm n) (h : Γ ⊢[PRAAx] prefixIntegral P N)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) : Γ ⊢[PRAAx] integral (exponentCoefficient P N i) := by
  ipra_elim h at i with [hi] using [prefixIntegral]

/-- The degree convolution of a buffer with integral coefficients and a polynomial minor is
integral. -/
theorem convolution_integral (P N E b m e : PTm n) (h : Γ ⊢[PRAAx] prefixIntegral P N) :
    Γ ⊢[PRAAx] integral (degreeConvolution P (polynomialMinor E b m (horizon E b m)) N (m * horizon E b m) e) := by
  unfold degreeConvolution
  refine integral_sum _ _ _ ?_
  ipra_enter [hi] with [h]
  refine integral_congr (degree_body_at _ _ _ _ _ (var 0)).eqSymm ?_
  unfold degreeTerm
  exact integral_select _ _ _ integral_zero (integral_mul _ _
    (integral_congr (exponent_inside _ _ (var 0) (Order.le_of_lt_succ hi)) (prefix_integral_at _ _ (var 0) h hi))
    (minor_coefficient_integral _ _ _ _))

/-! ## The filling polynomial -/

private def fillingSyntax (F b d : PTm n) : BFm n :=
  let X := exponentCoefficient (Syn.shift (fillingPolynomial F b d)) (Syn.shift (fillingHorizon F b d)) (var 0)
  .all (succ (fillingHorizon F b d)) (.eq (recode X) (signed (integerPos X) (integerNeg X)))

theorem filling_prefix_integral (F b d : PTm n) :
    Γ ⊢[PRAAx] prefixIntegral (fillingPolynomial F b d) (fillingHorizon F b d) := by
  let P := prefixIntegral (fillingPolynomial (Syn.shift F) (Syn.shift b) (var 0))
    (fillingHorizon (Syn.shift F) (Syn.shift b) (var 0))
  have hstep {Δ : List (Fm PTm (n + 1))} (d' : PTm (n + 1))
      (prev : Δ ⊢[PRAAx] prefixIntegral (fillingPolynomial (Syn.shift F) (Syn.shift b) d')
        (fillingHorizon (Syn.shift F) (Syn.shift b) d')) :
      Δ ⊢[PRAAx] prefixIntegral (fillingPolynomial (Syn.shift F) (Syn.shift b) (succ d'))
        (fillingHorizon (Syn.shift F) (Syn.shift b) (succ d')) := by
    unfold prefixIntegral
    ipra_enter [he] with [prev]
    exact integral_congr (filling_coefficient_succ _ _ _ (var 0) (Order.le_of_lt_succ he)).eqSymm
      (convolution_integral _ _ _ _ _ _ prev)
  have all : Γ ⊢[PRAAx] .all P :=
    induction_of_formula (fillingSyntax (Syn.shift F) (Syn.shift b) (var 0)) (P := P) rfl
      (by
        simp [P, Syn.inst_zero, Syn.subst_inst_shift]
        unfold prefixIntegral
        ipra_enter [he]
        exact integral_congr ((exponent_inside _ _ _ (Order.le_of_lt_succ he)).eqTrans
          ((entry_congr (fold_zero _ _)
            ((congrMonus (empty_filling_horizon _ _) (.eqRefl _)).eqTrans (zero_monus _))).eqTrans
            (singleton_lookup _))).eqSymm integral_one)
      (by simpa [P, Syn.repl_zero, subst_repl_shift] using hstep (var 0) (Prf.hyp0 : P :: Γ.map Fm.shift ⊢[PRAAx] P))
  simpa [P, Syn.inst_zero, Syn.subst_inst_shift] using all.allE d

/-- Every coefficient of a filling polynomial is integral. -/
theorem filling_coefficient_integral (F b d e : PTm n) :
    Γ ⊢[PRAAx] integral (exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e) :=
  .orE (lt_or_le (fillingHorizon F b d) e)
    (integral_congr (exponent_outside _ _ _ Prf.hyp0).eqSymm integral_zero)
    (prefix_integral_at _ _ e (filling_prefix_integral F b d) (Order.lt_succ_of_le Prf.hyp0))

/-! ## The coefficient table -/

/-- Every cell of a coefficient table is integral. -/
theorem coefficient_table_integral (F b d count H i j : PTm n) (hi : Γ ⊢[PRAAx] lt i count)
    (hj : Γ ⊢[PRAAx] le j H) : Γ ⊢[PRAAx] integral (cell (coefficientTable F b d count H) i j) :=
  integral_congr (coefficient_table_at F b d count H i j hi hj).eqSymm
    (filling_coefficient_integral (entry F i) b d j)

/-- The absolute value of the integer in a cell of a coefficient table is at most the code of the
table. -/
theorem coefficient_table_integer_le (F b d count H i j : PTm n) (hi : Γ ⊢[PRAAx] lt i count)
    (hj : Γ ⊢[PRAAx] le j H) :
    Γ ⊢[PRAAx] le (integerPos (cell (coefficientTable F b d count H) i j) +
      integerNeg (cell (coefficientTable F b d count H) i j)) (coefficientTable F b d count H) :=
  le_trans (integer_parts_le _ _ _ (coefficient_table_integral F b d count H i j hi hj))
    (le_trans (entry_le_code (entry (coefficientTable F b d count H) i) j)
      (entry_le_code (coefficientTable F b d count H) i))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegralCoefficients
