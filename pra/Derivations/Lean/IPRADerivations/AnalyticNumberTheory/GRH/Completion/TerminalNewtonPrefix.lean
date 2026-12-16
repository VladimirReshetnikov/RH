import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonOrder
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SignedBlocks

/-! The ordered valuations on the Newton path use the general
signed block and equality results. Keep the original names available
to the Newton path and determinant estimates. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonPrefix

export LeanProofs.IPRA.ZB (subst_val subst_sum)
export LeanProofs.IPRA.Analysis.SignedBlocks (subst_zle orderedAt subst_orderedAt sorted subst_sorted compare block plateau)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonPrefix
