import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeResult
import IPRADerivations.Algebra.FiniteSeries.IsogenyFactor

/-! # A complementary factor in the monic packet -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ}

def isogenyFactor (q p D I R S P K : PTm n) :=
  scalarVector p I one P ≐ digitRows p I zero ⋏
    monicMul q D R S K P ≐ scalarVector q D p (unit (monicPacket q D R S))
ipra_subst isogenyFactor [subst_scalarVector,subst_digitRows,subst_monicMul,subst_unit,subst_monicPacket]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
