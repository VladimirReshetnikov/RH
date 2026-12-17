import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.GeometricDecayLogBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDecayLogCount
import IPRADerivations.Foundations.PowerTactics

/-!
# The logarithm inequality from a lower bound of the logarithm in the base `3`

Re-exports `baseThreeLower`, `levelEnough`, `three_fifteen`, and `log_enough_of_base_three`
from `LeanProofs.IPRA.Analysis.GeometricDecayLogBudget`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBridge

export LeanProofs.IPRA.Analysis.GeometricDecayLogBudget
  (baseThreeLower levelEnough three_fifteen log_enough_of_base_three)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDecayLogBridge
