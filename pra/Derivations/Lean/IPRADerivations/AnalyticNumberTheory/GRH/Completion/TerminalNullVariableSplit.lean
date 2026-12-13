import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableAddress

/-! The box bound excludes carries on every contributing pair of coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_splits (w T N F r c i j : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F r N)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N)
    (room : Γ ⊢[PRAAx] le (traceHeightSum F r r + sndT c) T)
    (hj : Γ ⊢[PRAAx] le j (columnDegree c (succ T))) :
    Γ ⊢[PRAAx] splits w (succ T) N (fillingPolynomial F (succ T) r) (columnMinor c (succ T))
      (fillingHorizon F (succ T) r) (columnDegree c (succ T)) i j := by
  unfold splits
  ipra_enter [hi,hc] with [labels,bounds,room,hj]
  have a := filling_address F (succ T) r i N labels hi
  have b := minor_address (succ T) N c j bounds hj hc
  exact product_of_addresses _ _ _ _ _ _ _ a.andE₁ b.andE₁
    (le_congr (congrAdd a.andE₂ b.andE₂).eqSymm (.eqRefl _) room)

theorem adjoin_value (w T N F r c : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F r N)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N)
    (room : Γ ⊢[PRAAx] le (traceHeightSum F r r + sndT c) T) :
    Γ ⊢[PRAAx] value w (succ T) N
      (product (fillingPolynomial F (succ T) r) (columnMinor c (succ T))
        (fillingHorizon F (succ T) r) (columnDegree c (succ T)))
      (fillingHorizon F (succ T) r + columnDegree c (succ T)) ≐
      qmul (value w (succ T) N (fillingPolynomial F (succ T) r) (fillingHorizon F (succ T) r))
        (value w (succ T) N (columnMinor c (succ T)) (columnDegree c (succ T))) := by
  apply product_value
  ipra_enter [_hi] with [labels,bounds,room] using [subst_compatible,subst_fillingHorizon,
    subst_columnDegree,subst_fillingPolynomial,subst_columnMinor,subst_traceHeightSum,
    subst_retainedLabelRange,subst_columnsLabelRange]
  unfold compatible
  ipra_enter [hj] with [labels,bounds,room] using [subst_splits,subst_fillingHorizon,
    subst_columnDegree,subst_fillingPolynomial,subst_columnMinor,subst_traceHeightSum,
    subst_retainedLabelRange,subst_columnsLabelRange]
  exact filling_splits _ _ _ _ _ _ _ _ labels bounds room (Common.le_of_lt_succ hj)

#print axioms filling_splits
#print axioms adjoin_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
