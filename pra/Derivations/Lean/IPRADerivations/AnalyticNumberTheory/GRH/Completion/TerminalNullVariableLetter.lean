import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableSingle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstSpecialization

/-! Encode a one-variable address using a single label. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def letter (a : PTm n) := sequence (var 1) one a
ipra_subst letter

theorem letter_at (a i : PTm n) (hi : Γ ⊢[PRAAx] lt i one) :
    Γ ⊢[PRAAx] entry (letter a) i ≐ a := by
  simpa [inst2,letter] using
    sequence_decode (Γ := Γ) (var 1) (x := a) hi

theorem letter_range (a N : PTm n) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] labelRange (letter a) one N := by
  unfold labelRange
  ipra_enter [hi] with [ha] using [subst_letter]
  exact lt_congr (letter_at _ _ hi).eqSymm (.eqRefl _) ha

theorem letter_power (a b : PTm n) :
    Γ ⊢[PRAAx] labelPowerSum (letter a) b one ≐ pw b a := by
  refine (label_power_sum_congr (var 1) (pw b a) (letter a) b one ?_).eqSymm.eqTrans ?_
  · ipra_enter [hi] using [subst_letter,pw,subst_ap2]
    simp only [inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    exact congrPw (.eqRefl _) (letter_at _ _ hi).eqSymm
  · have h := (sum_succ (Γ := Γ) (var 1) zero (pw b a)).eqTrans
      ((congrAdd (sum_zero _ _) (.eqRefl _)).eqTrans (zero_add _))
    simpa using h

#print axioms letter_at
#print axioms letter_range
#print axioms letter_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
