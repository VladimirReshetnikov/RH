import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossGram

/-! Local column tests and the resulting bound on the crossed Gram matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGram

export LeanProofs.IPRA.Analysis.RationalWeightedGram
  (columnRow columns row matrix subst_columnRow subst_columns subst_row subst_matrix
   column get column_test dot_entry gram_integral)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGram
