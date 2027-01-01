import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianResidueSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialSpacing

/-! The two determinant programs use the same signed words. Identify the reduction of the Gaussian coefficient sum with the address sum at the lifted modulus, including cancellations. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul qadd_canonical qmul_canonical)
open GaussianRationalSyntheticCoefficientValues
  (qadd_recode_left qadd_recode_right qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qadd_congr qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_zero signed_one)
open SourceCoefficientReductionIntegerReading
  (integerPos integerNeg subst_integerPos subst_integerNeg integral subst_integral integer_parts_of_reading)
open SourceCoefficientReductionIntegralCoefficients (integral_sum)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (signPoint sign_even sign_odd)
open GaussianRationalMetric (qnegative qnegative_canonical)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count parity parity_cases)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open HeckeColengthResidueDeterminant (signTerm)
open TerminalFillingPolynomialMinor (signedTermAtDegree signed_term_at_matching_degree
  signed_term_at_other_degree termAddress signedBody signed_body_at signedWordsAtDegree)
open SourceCoefficientReductionIntegralCoefficients (signed_term_integral)
open SourceCoefficientReductionIntegerReading (integral_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_sign (q m s : PTm n) :
    Γ ⊢[PRAAx] integerLift q (signPoint m (wordCode m s)) ≐ signTerm q m s := by
  change Γ ⊢[PRAAx] integerLift q _ ≐ sel (parity m (wordCode m s)) (monus q one) one
  ipra_cases (parity_cases m (wordCode m s)) as [even,odd]
  · have read := (recode_congr (sign_even _ _ even)).eqTrans
      ((recode_eq _ qone_canonical).eqTrans signed_one.eqSymm)
    have h := integer_parts_of_reading _ _ _ read
    unfold integerLift
    ipra_rw [h.andE₁,h.andE₂,sel_zero even,monus_zero,zero_monus]
    ipra_ring
  · have read := (recode_congr (sign_odd _ _ odd)).eqTrans
      ((recode_eq _ (qnegative_canonical _)).eqTrans
        ((RationalGaussianEmbedding.negative_congr signed_one.eqSymm).eqTrans (signed_neg one zero)))
    have h := integer_parts_of_reading _ _ _ read
    unfold integerLift
    ipra_rw [h.andE₁,h.andE₂,sel_one odd,monus_zero,zero_monus]
    ipra_ring

theorem lift_signed_term (q E b m s j : PTm n) :
    Γ ⊢[PRAAx] integerLift q (signedTermAtDegree E b m s j) ≐ signedAddress q one E b m j s := by
  have addr := signed_address_scaled (Γ := Γ) q one E b m j s (le_refl _)
  ipra_rw [one_mul _] at addr using [subst_signedAddress]
  refine .eqTrans ?_ addr.eqSymm
  ipra_cases (eq_or_ne (termAddress E b m (wordCode m s) m) j) as [same,diff]
  · ipra_rw [signed_term_at_matching_degree _ _ _ _ _ same,eqb_of_eq same] using [subst_integerLift]
    exact (lift_sign q m s).eqTrans (Common.mul_one_right _).eqSymm
  · ipra_rw [signed_term_at_other_degree _ _ _ _ _ diff,eqb_of_ne diff] using [subst_integerLift]
    exact (integer_lift_zero q).eqTrans (mul_zero _).eqSymm

theorem lift_signed_sum (q E b m j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (integerLift q (signedWordsAtDegree E b m j)) q ≐
      rem (addressSum q one E b m j) q := by
  refine (lift_sum signedBody signedAddressBody q (count m) (pairT E (pairT b (pairT m j)))
    (addressParams q one E b m j) hq ?_).andE₂
  unfold liftedTerms
  ipra_enter [_hs] using [subst_addressParams]
  ipra_rw [signed_body_at,signed_address_at] using [subst_integral,subst_integerLift]
  exact .andI (signed_term_integral _ _ _ _ _) (congrAp2 remF (lift_signed_term _ _ _ _ _ _) (.eqRefl _))

#print axioms lift_sign
#print axioms lift_signed_term
#print axioms lift_signed_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
