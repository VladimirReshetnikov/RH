import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableValue

/-! Sum the signed determinant grid by permutation and by degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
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

def signedData (w b N E m : PTm n) := pairT (point w b N) (pairT E m)
ipra_subst signedData

def signedGrid : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  qmul (inst2 weight (var 0) x)
    (signedTermAtDegree (fstT y) (fstT (sndT x)) (sndT y) (var 1) (var 0))

theorem signed_grid_at (w b N E m e t : PTm n) :
    Γ ⊢[PRAAx] inst3 signedGrid e t (signedData w b N E m) ≐
      qmul (monomial w b N e) (signedTermAtDegree E b m t e) := by
  ipra_eval [weight,subst_monomial,signedGrid,signedData,point,subst_inst2,subst_qmul,subst_signedTermAtDegree]

theorem signed_row (w b N E m e : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row signedGrid e (count m) (signedData w b N E m) ≐
      qmul (monomial w b N e) (signedWordsAtDegree E b m e) := by
  refine Prf.eqTrans ?_ (sum_multiply TerminalFillingPolynomialMinor.signedBody _ _
    (pairT E (pairT b (pairT m e))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_signedData,subst_pairT,subst_monomial]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((signed_grid_at _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (TerminalFillingPolynomialMinor.signed_body_at _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

theorem signed_column (w b N E m t d : PTm n)
    (hd : Γ ⊢[PRAAx] lt (termAddress E b m (wordCode m t) m) d) :
    Γ ⊢[PRAAx] column signedGrid t d (signedData w b N E m) ≐
      qmul (signPoint m (wordCode m t)) (monomial w b N (termAddress E b m (wordCode m t) m)) := by
  refine Prf.eqTrans ?_ (weight_delta _ _ _ _ _ _ hd)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_he] using [subst_pairT,subst_signedData,subst_point,subst_termAddress,
    subst_wordCode,subst_signPoint]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((signed_grid_at _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (delta_body_at _ _ _ _).eqSymm
  unfold signedTermAtDegree
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    ((multiply_body_at _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (weight_at _ _ _ _)))).eqSymm
  exact (qmul_commutative _ _).eqTrans ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
    (qmul_associative _ _ _))

#print axioms signed_grid_at
#print axioms signed_row
#print axioms signed_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
