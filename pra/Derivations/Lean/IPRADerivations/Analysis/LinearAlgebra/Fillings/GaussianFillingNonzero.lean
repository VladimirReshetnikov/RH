import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalNullVariableFilling
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProductDegree
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.Chain

/-! # Nonvanishing from a Kronecker evaluation

A single assignment with nonzero product of minors detects a nonzero
coefficient whenever the radix exceeds the total height. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalHorner (qzero)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms zeroTerms)
open GaussianRationalPolynomialDegree (nonzeroCoefficients allZero flag_cases all_zero_of_flag_zero
  nonzero_of_flag_one)
open GaussianRationalPolynomialProductDegree (raw_zero_right)
open GaussianTranslatedNonconstant (recode_congr zero_prefix_at subst_zeroPrefix)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open TerminalNullFrame.MinorSubst (fillingValue)
open TerminalNullFrame.MonomialValue (filling_value subst_value subst_point term_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {w b N F r P d : PTm n}

theorem kronecker_value_zero (w b N : PTm n) (h : Γ ⊢[PRAAx] allZero P d) :
    Γ ⊢[PRAAx] TerminalNullFrame.MonomialValue.value w b N P d ≐ qzero := by
  unfold allZero at h
  refine sum_zero_of_terms _ _ _ ?_
  unfold zeroTerms
  ipra_enter [he] with [h] using [subst_zeroPrefix,subst_point]
  exact (term_at _ _ _ _ _ _).eqTrans (raw_zero_right _ _
    ((recode_congr (exponent_inside _ _ _ (Order.le_of_lt_succ he))).eqTrans
      (zero_prefix_at _ _ _ h (Order.lt_succ_of_le (Common.monus_le_self _ _)))))

theorem nonzero_of_kronecker_value
    (h : Γ ⊢[PRAAx] neg (TerminalNullFrame.MonomialValue.value w b N P d ≐ qzero)) :
    Γ ⊢[PRAAx] nonzeroCoefficients P d := by
  ipra_cases (flag_cases P d) as [z,o] with [h]
  · exact .botE _ (h.impE (kronecker_value_zero _ _ _ (all_zero_of_flag_zero _ _ z)))
  · exact nonzero_of_flag_one _ _ o

theorem filling_nonzero_of_value (lab : Γ ⊢[PRAAx] columnsLabelRange F r N)
    (size : Γ ⊢[PRAAx] lt (traceHeightSum F r r) b)
    (hne : Γ ⊢[PRAAx] neg (fillingValue w F r ≐ qzero)) :
    Γ ⊢[PRAAx] nonzeroCoefficients (fillingPolynomial F b r) (fillingHorizon F b r) := by
  have hz := filling_value w (pred b) N F r lab (Common.le_pred_of_lt size)
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) size)
  ipra_rw [← pos] at hz using [subst_value,subst_fillingPolynomial,subst_fillingHorizon]
  exact nonzero_of_kronecker_value (w := w) (b := b) (N := N)
    (.impI (hne.wk.impE (hz.eqSymm.wk.eqTrans Prf.hyp0)))

#print axioms kronecker_value_zero
#print axioms nonzero_of_kronecker_value
#print axioms filling_nonzero_of_value

end LeanProofs.IPRA.Analysis.GaussianFillingAction
