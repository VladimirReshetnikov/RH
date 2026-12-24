import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramCap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramLogBound

/-! The logarithmic size bound for a metric given by a table of its own.
The metric `H` has a certificate when each of its cells equals the
corresponding cell of `Lᵀ D₀ L`. Then the determinant `Q` of `Yᵀ H Y` is
not zero, and it has the logarithmic bound that holds for the metric
`Lᵀ D₀ L` itself. The code of `H` is not changed. The product
comparison for the same metric is general and is
`Analysis.RationalGramCeiling.factored_ceiling`. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramFactored

export LeanProofs.IPRA.Analysis.RationalGramLogBound (factored_under)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramFactored
