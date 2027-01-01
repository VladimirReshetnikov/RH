import IPRADerivations.Foundations.SequenceBounds
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianIntegralSigns
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialRows
import IPRADerivations.Foundations.BoundedSyntaxInduction
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Integral coefficients of products of minors

Each coefficient of a minor is a signed sum indexed by permutation
words. A bounded induction on the number of columns preserves integrality
through the degree convolution. The common padded table therefore has
integral entries, with absolute value bounded by the table code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegralCoefficients

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeTerm degreeConvolution)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (singleton_lookup)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SourceCoefficientReductionIntegerReading
  (integerPos integerNeg integral integral_zero integral_one integral_congr integral_mul integer_parts_le)
open LeanProofs.IPRA.Foundations.SequenceBounds (entry_le_code)
open TerminalFillingPolynomialMinor
  (polynomialMinor horizon signedTermAtDegree signedBody signed_body_at signedWordsAtDegree
    computed_minor_coefficient_at_degree)
open TerminalFillingPolynomialProduct
  (fillingPolynomial fillingHorizon empty_filling_horizon filling_coefficient_succ)
open TerminalFillingPolynomialRows (coefficientTable coefficient_table_at)

open private degreeBody degree_body_at from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution
open private fold_zero from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

export SourceCoefficientReductionIntegerReading (integral_select integral_sum)

/-! ## The coefficients of a minor -/

theorem signed_term_integral (E b m t e : PTm n) : Γ ⊢[PRAAx] integral (signedTermAtDegree E b m t e) :=
  integral_mul _ _ (integral_sign _ _) (integral_delta _ _)

theorem signed_words_integral (E b m e : PTm n) : Γ ⊢[PRAAx] integral (signedWordsAtDegree E b m e) := by
  refine integral_sum signedBody (count m) (pairT E (pairT b (pairT m e))) ?_
  ipra_enter [hi]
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

theorem filling_prefix_integral (F b d : PTm n) :
    Γ ⊢[PRAAx] prefixIntegral (fillingPolynomial F b d) (fillingHorizon F b d) := by
  ipra_binduct d
  · ipra_enter [he]
    exact integral_congr ((exponent_inside _ _ _ (Order.le_of_lt_succ he)).eqTrans
      ((entry_congr (fold_zero _ _)
        ((congrMonus (empty_filling_horizon _ _) (.eqRefl _)).eqTrans (zero_monus _))).eqTrans
        (singleton_lookup _))).eqSymm integral_one
  · ipra_step [ih]
    ipra_enter [he] with [ih]
    exact integral_congr (filling_coefficient_succ _ _ _ (var 0) (Order.le_of_lt_succ he)).eqSymm
      (convolution_integral _ _ _ _ _ _ ih)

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

#print axioms signed_term_integral
#print axioms signed_words_integral
#print axioms minor_coefficient_integral
#print axioms prefix_integral_at
#print axioms convolution_integral
#print axioms filling_prefix_integral
#print axioms filling_coefficient_integral
#print axioms coefficient_table_integral
#print axioms coefficient_table_integer_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionIntegralCoefficients

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (canonical subst_canonical canonical_congr)
open GaussianRationalSyntheticDivision (qzero_canonical qone_canonical)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open GaussianRationalMonicReduction (singleton_lookup)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon
  subst_fillingPolynomial subst_fillingHorizon empty_filling_horizon filling_coefficient_succ)
open private fold_zero from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_coefficient_canonical (F b d e : PTm n) :
    Γ ⊢[PRAAx] canonical (exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e) := by
  ipra_cases (lt_or_le (fillingHorizon F b d) e) as [large,small]
  · exact canonical_congr (exponent_outside _ _ _ large) qzero_canonical
  ipra_cases (zero_or_succ d) as [base,step] with [small]
  · ipra_rw [base] at small using [subst_fillingHorizon]
    ipra_rw [base] using [subst_canonical,subst_exponentCoefficient,subst_fillingPolynomial,subst_fillingHorizon]
    exact canonical_congr ((exponent_inside _ _ _ small).eqTrans
      ((entry_congr (fold_zero _ _)
        ((congrMonus (empty_filling_horizon _ _) (.eqRefl _)).eqTrans (zero_monus _))).eqTrans
        (singleton_lookup _))) qone_canonical
  · ipra_rw [step] at small using [subst_fillingHorizon]
    ipra_rw [step] using [subst_canonical,subst_exponentCoefficient,subst_fillingPolynomial,subst_fillingHorizon]
    exact canonical_congr (filling_coefficient_succ _ _ _ _ small) (sum_canonical _ _ _)

#print axioms filling_coefficient_canonical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
