import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullExtraEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainCovariance
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.BlockSelection
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PowerSums
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.BlockDegree
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PaidFraction

/-! # Power block arithmetic used by the replay and word proofs

Both arguments select the final entry of each block. The shared library
supplies its grade, value and integral weight, and compares the resulting
expansion with the full sum. Keep the former local names for the replay
tables and the word substitutions. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

export LeanProofs.IPRA.Analysis.GradedExponential
  (powerWhole subst_powerWhole powerTail subst_powerTail power_whole_le power_numerator
   powerFraction subst_powerFraction powerWeight subst_powerWeight power_weight_integral
   power_fraction_split powerIndices powerLength powerGrades powerValues powerExtra powerScalar
   subst_powerIndices subst_powerLength subst_powerGrades subst_powerValues subst_powerExtra
   subst_powerScalar powerTerm subst_powerTerm selectedGrades subst_selectedGrades selectedWeight
   subst_selectedWeight selectedValues subst_selectedValues power_term_eq packPower
   subst_packPower pack_length pack_scalar pack_indices pack_grades pack_values pack_extra
   pack_term emptyPack subst_emptyPack empty_pack_term powerData subst_powerData powerBody
   selectedBody powerSum subst_powerSum gradeTable subst_gradeTable selectedTable
   subst_selectedTable power_body_at grade_table_at selected_table_at power_term_at power_sum_eq
   picked subst_picked grade_table_length picked_grade picked_value picked_integral)

export LeanProofs.IPRA.Analysis.RationalNaturalFractions (scale_fraction)

namespace LiftSubst

export LeanProofs.IPRA.Analysis.GradedExponential.BlockDegree
  (mass subst_mass mass_at lastDegrees subst_lastDegrees last_degree_at mass_lower)

export LeanProofs.IPRA.Analysis.GradedExponential
  (paidFraction subst_paidFraction paid_fraction_split paid_fraction_integral
   paid_fraction_weighted)

end LiftSubst

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
