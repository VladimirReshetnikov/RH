import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramCap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramLogBound

/-! # Logarithmic bounds from per-column Gram caps

Bridge between general per-column Hadamard bounds in `RationalGramColumnBound`
and GRH `under` completion statements. Gives logarithmic `under` estimates for
`Q = det(Yᵀ H Y)` from a single logarithmic bound on the product
`(∏_{i < m} a(i, y)) / (∏_{i < m} d(i, y))` of per-column rational caps, for
any framed, certified (`Lᵀ D₀ L`), or cellwise-certified metric `H`. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramColumn

export LeanProofs.IPRA.Analysis.RationalGramLogBound (framed_column_under certified_column_under factored_column_under)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramColumn
