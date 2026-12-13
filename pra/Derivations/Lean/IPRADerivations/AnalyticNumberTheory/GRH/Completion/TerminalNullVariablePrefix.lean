import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFillingSplits

/-! Read the label and radix bounds needed at each prefix of the filling. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalFillingKronecker (substitutedExponent totalDegree
  digit_of_exponent_sum labelRange subst_labelRange labelPowerSum subst_labelPowerSum)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero canonical)
open GaussianRationalReciprocal (power subst_power power_zero power_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right qone_canonical)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative power_add)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_canonical)
open GaussianRationalProductAlgebra (product_multiply)
open GaussianRationalFiniteSum (sum subst_sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (row column rowBody columnBody row_entry column_entry
  rowSumBody columnSumBody row_sum_at column_sum_at rowFirst columnFirst fubini)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open TerminalFillingKronecker (labelCounts subst_labelCounts label_counts_total_degree
  label_power_sum_as_substitution label_power_sum_digit)
open GaussianRationalProductAlgebra (product_one_of_terms oneTerms)
open GaussianRationalFiniteProduct (product_split product_index_congr offset_at raw_one_left)
open GaussianTranslatedNonconstant (recode subst_recode)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open HeckeColengthMonicUnitReading (power_digit)
open GaussianRationalReciprocal (power_succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence)
open TerminalFillingKronecker (label_power_sum_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit count subst_count)
open TerminalFillingPolynomialMinor (termAddress subst_termAddress term_address_as_label_power_sum
  term_address_succ term_address_zero selectedLabelWord subst_selectedLabelWord selected_label_at)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange columns_label_range_at)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open MinorSubst (evaluation evaluation_at subst_evaluation)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound)
open GaussianScalarDeterminant (scalarDet subst_scalarDet factorBody factorData subst_factorData
  factor_body_at rawProduct subst_rawProduct scalar_leibniz scalarSum)
open TerminalFillingPolynomialMinor (term_address_bound horizon subst_horizon horizon_covers
  signedTermAtDegree subst_signedTermAtDegree signed_term_at_matching_degree signed_term_at_other_degree
  signedWordsAtDegree subst_signedWordsAtDegree computed_minor_coefficient_at_degree)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient
  exponent_inside exponent_outside)
open GaussianRationalHorner (qmul_canonical)
open GaussianPolynomialDeterminantTerms (signPoint subst_signPoint)
open GaussianRationalMatrixFiniteSums (deltaSum delta_body_at sum_delta_canonical)
open GaussianRationalFiberVandermonde (delta subst_delta)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree subst_columnMinor subst_columnDegree)
open TerminalBorderingCofactorCoefficient (retainedLabelRange subst_retainedLabelRange)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon empty_filling_horizon filling_horizon_succ)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum traceCounts
  trace_count_invariant forwardHeightBody full_trace_height_sum)
open TerminalFillingMinorSupport (coefficientWord minor_coefficient_word_support)
open TerminalFillingSupportTrace (coefficientSupported trace_addresses_recover_degree)
open SourceCoefficientReductionPivotDigits (trace_labels_bound_of_columns)
open private fold_zero fold_succ from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct
open MinorSubst (fillingValue subst_fillingValue evaluate_at)
open GaussianRationalPolynomialProduct (product subst_product)
open SourceCoefficientReductionPivotLayout (subst_columnLabelRange)
open private sum_prefix_le from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFillingSplits

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_labels (F r N i : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F r N) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] columnsLabelRange F i N := by
  unfold columnsLabelRange
  ipra_enter [hj] with [hi,labels] using [subst_columnsLabelRange,subst_columnLabelRange]
  ipra_elim labels at (var 0) with [lt_of_lt_of_le hj (le_of_lt hi)] using [columnsLabelRange]

theorem prefix_room (F r T i : PTm n)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F r r) T) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] le (traceHeightSum F i i + sndT (entry F i)) T := by
  have total := le_congr (full_trace_height_sum F r) (.eqRefl _) radix
  have hp := sum_prefix_le forwardHeightBody (succ i) r F hi
  have step := sum_succ' (Γ := Γ) forwardHeightBody i F
  simp only [forwardHeightBody,inst2,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] at step
  exact le_congr (step.eqTrans (congrAdd (full_trace_height_sum F i).eqSymm (.eqRefl _)))
    (.eqRefl _) (le_trans hp total)

#print axioms prefix_labels
#print axioms prefix_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
