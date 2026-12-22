import IPRADerivations.Foundations.SignedNetBudget

/-! # The signed budget for one copy of the determinant

The maximum uses one signed floor at a fixed residual and period.
The budget, its monotonicity and the maximum test work at every
variable arity. The determinant uses them at arity one. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

export LeanProofs.IPRA.Foundations.SignedNetBudget
  (perCopy originalNet archMaximum original_net_iff_maximum original_net_mono)

#print axioms original_net_iff_maximum
#print axioms original_net_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
