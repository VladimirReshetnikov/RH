import IPRADerivations.Algebra.FiniteSeries.MonicShiftBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonicBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBinomialRoot

/-! # Powers of the generator for the theta coefficient instance -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generatorPower (q D R S i : PTm n) := monicPower q D R S (MonicBasis.basis q D one) i
ipra_subst generatorPower [subst_monicPower,MonicBasis.subst_basis]

export MonicCoefficients (shifted_basis shiftBody shift_at shift_row shiftVector subst_shiftVector
  shift_vector)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
