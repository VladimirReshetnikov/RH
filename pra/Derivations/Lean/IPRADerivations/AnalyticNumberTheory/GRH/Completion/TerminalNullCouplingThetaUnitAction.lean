import IPRADerivations.Algebra.FiniteSeries.UnitReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! # The packed monic coefficient unit reduces coordinates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

scoped instance packetUnitReduction : UnitReduction where
  unit_action := monic_unit_action

#print axioms packetUnitReduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
