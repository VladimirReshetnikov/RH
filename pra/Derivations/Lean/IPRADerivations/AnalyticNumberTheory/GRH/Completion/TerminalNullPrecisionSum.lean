import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ExpansionPrecision

/-! Re-export the graded expansion and rational precision bounds used by the replay proofs. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

export LeanProofs.IPRA.Analysis.GradedExponential
  (gradedList subst_gradedList graded_list_at gradedFactors gradedShifts gradeOutput
   subst_gradedFactors subst_gradedShifts subst_gradeOutput graded_product graded_product_shift
   exponentialGrade exponentialWhole exponentialOrder subst_exponentialGrade
   subst_exponentialWhole subst_exponentialOrder graded_surplus graded_exponential_cover
   graded_numerator gradedExponentialTerm subst_gradedExponentialTerm expansionTerm
   subst_expansionTerm graded_exponential_integral expansionData subst_expansionData
   expansionBody expansion_body_at expansionSum subst_expansionSum
   precision_graded_scalar precision_graded_entry precision_graded_list precision_graded_output
   precision_raise precision_exponential_numerator precision_exponential expansionMatch
   subst_expansionMatch precision_weighted expansionPrecision subst_expansionPrecision
   expansion_precision_at precision_sum precision_sum_value)

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
  (graded_fraction_integral precision_cancel fraction_cross_same_denominator precision_fraction
   precision_remainder precision_natural_fraction)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
