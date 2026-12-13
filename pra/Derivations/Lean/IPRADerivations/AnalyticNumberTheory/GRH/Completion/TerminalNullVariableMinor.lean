import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableGrid

/-! Interchange the exponent and permutation sums to evaluate a minor at arbitrary variables. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_rows (w b N E m : PTm n) :
    let d := m*horizon E b m
    Γ ⊢[PRAAx] value w b N (TerminalFillingPolynomialMinor.polynomialMinor E b m (horizon E b m)) d ≐
      rowFirst signedGrid (succ d) (count m) (signedData w b N E m) := by
  intro d
  dsimp only [d]
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [he] using [subst_pairT,subst_point,subst_signedData,subst_count,subst_horizon,
    TerminalFillingPolynomialMinor.subst_polynomialMinor]
  rw [← GaussianRationalFubini.row_sum_body_at]
  have lower := Common.le_of_lt_succ he
  refine (term_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_sum_at _ _ _ _).eqSymm)
  exact (qmul_congr (.eqRefl _) ((exponent_inside _ _ _ lower).eqTrans
    (computed_minor_coefficient_at_degree _ _ _ _ lower))).eqTrans (signed_row _ _ _ _ _ _).eqSymm

theorem minor_term (w T N E m t : PTm n)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange E m N)
    (hm : Γ ⊢[PRAAx] le m T) (ht : Γ ⊢[PRAAx] lt t (count m)) :
    let b := succ T
    Γ ⊢[PRAAx] column signedGrid t (succ (m*horizon E b m)) (signedData w b N E m) ≐
      GaussianScalarDeterminant.signedTerm (evaluation w E m) m t := by
  intro b
  have h : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m (wordCode m t) m) m N := by
    ipra_elim bounds at t with [ht] using [retainedLabelRange,subst_labelRange,
      subst_selectedLabelWord,subst_wordCode]
  have hd := term_address_bound (Γ := Γ) E b m _ (wordCode m t) m (horizon_covers _ _ _) (le_refl _)
  exact (signed_column _ _ _ _ _ _ _ (Order.lt_succ_of_le hd)).eqTrans
    (qmul_congr (.eqRefl _) (raw_product w T N E m _ h hm).eqSymm)

theorem minor_value (w T N c : PTm n)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N)
    (hm : Γ ⊢[PRAAx] le (sndT c) T) :
    Γ ⊢[PRAAx] value w (succ T) N (columnMinor c (succ T)) (columnDegree c (succ T)) ≐
      MinorSubst.columnValue w c := by
  refine (minor_rows _ _ _ _ _).eqTrans ((GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (scalar_leibniz _ _).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [bounds,hm] using [subst_retainedLabelRange,subst_horizon,subst_signedData,
    subst_pairT,subst_evaluation]
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (column_sum_at _ _ _ _).eqTrans ((minor_term _ _ _ _ _ _ bounds hm ht).eqTrans
    (GaussianScalarDeterminant.signed_body_at _ _ _).eqSymm)

#print axioms minor_rows
#print axioms minor_term
#print axioms minor_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
