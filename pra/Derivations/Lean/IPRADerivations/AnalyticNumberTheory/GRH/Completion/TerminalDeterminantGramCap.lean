import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramLogBound

/-! Price the logarithm of a Gram determinant by the prices of two
column caps. Hadamard's bound gives the product of the caps. The product
and power rules for `under` add their prices with the column counts, and
any larger exponent is allowed. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramCap

export LeanProofs.IPRA.Analysis.RationalLogarithmRate (under_weaken rational_under)
export LeanProofs.IPRA.Analysis.RationalGramLogBound (framed_under gram_under certified_under)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramCap
