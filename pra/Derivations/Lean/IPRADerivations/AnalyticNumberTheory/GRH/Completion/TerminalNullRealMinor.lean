import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealInteger

/-! Read the actual signed words in the Leibniz expansion. Every
degree has a real integer coefficient, including degrees outside
the stored polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero canonical canonical_congr)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical)
open GaussianRationalFiniteSum (sum_canonical subst_sum)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open TerminalFillingPolynomialMinor (signedBody signed_body_at signedTermAtDegree termAddress
  signedWordsAtDegree signed_term_at_matching_degree signed_term_at_other_degree
  polynomialMinor horizon computed_minor_coefficient_at_degree)
open GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem realInteger_word (E b m t e : PTm n) :
    Γ ⊢[PRAAx] realInteger (signedTermAtDegree E b m t e) := by
  ipra_cases (eq_or_ne (termAddress E b m (wordCode m t) m) e) as [yes,no]
  · exact realInteger_congr (signed_term_at_matching_degree _ _ _ _ _ yes) (realInteger_sign _ _)
  · exact realInteger_congr (signed_term_at_other_degree _ _ _ _ _ no) realInteger_zero

theorem realInteger_words (E b m e : PTm n) :
    Γ ⊢[PRAAx] realInteger (signedWordsAtDegree E b m e) := by
  apply realInteger_sum signedBody (count m) (pairT E (pairT b (pairT m e)))
  ipra_enter [ht] using [subst_pairT]
  exact realInteger_congr (signed_body_at _ _ _ (var 0) _) (realInteger_word _ _ _ _ _)

theorem realInteger_minor (E b m e : PTm n) :
    Γ ⊢[PRAAx] realInteger (exponentCoefficient (polynomialMinor E b m (horizon E b m))
      (m*horizon E b m) e) := by
  ipra_cases (lt_or_le (m*horizon E b m) e) as [large,small]
  · exact realInteger_congr (exponent_outside _ _ _ large) realInteger_zero
  exact realInteger_congr ((exponent_inside _ _ _ small).eqTrans
    (computed_minor_coefficient_at_degree _ _ _ _ small)) (realInteger_words _ _ _ _)

#print axioms realInteger_word
#print axioms realInteger_words
#print axioms realInteger_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
