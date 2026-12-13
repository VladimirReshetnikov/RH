import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableRaw

/-! Sum the encoded coefficients against monomials at an arbitrary variable assignment. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def point (w b N : PTm n) := pairT w (pairT b N)
ipra_subst point

def weight : PTm 2 :=
  monomial (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem weight_at (w b N e : PTm n) :
    Γ ⊢[PRAAx] inst2 weight e (point w b N) ≐ monomial w b N e := by
  ipra_eval [weight,point,subst_monomial]

def terms : PTm 2 :=
  qmul (inst2 weight (var 0) (fstT (var 1)))
    (exponentCoefficient (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

def value (w b N P d : PTm n) :=
  sum terms (succ d) (pairT (point w b N) (pairT P d))
ipra_subst value

theorem term_at (w b N P d e : PTm n) :
    Γ ⊢[PRAAx] inst2 terms e (pairT (point w b N) (pairT P d)) ≐
      qmul (monomial w b N e) (exponentCoefficient P d e) := by
  ipra_eval [terms,point,weight,subst_monomial,subst_qmul,subst_exponentCoefficient,subst_inst2]

theorem weight_delta (w b N d i a : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] deltaSum (GaussianRationalFiniteSum.multiplyBody weight) d i
      (pairT a (point w b N)) ≐ qmul a (monomial w b N i) := by
  have read := (multiply_body_at (Γ := Γ) weight a i (point w b N)).eqTrans
    (qmul_congr (.eqRefl _) (weight_at _ _ _ _))
  exact (sum_delta_canonical _ _ _ _ hi
    (GaussianRationalHorner.canonical_congr read (qmul_canonical _ _))).eqTrans read

#print axioms weight_at
#print axioms term_at
#print axioms weight_delta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
