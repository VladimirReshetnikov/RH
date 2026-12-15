import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.PolynomialWords.WeightedBinomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEndomorphismFactor
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! The generator of the weighted monic packet has Dth power p times u. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_root_power (q p D S u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    Γ ⊢[PRAAx] generatorPower q D R S D ≐
      scalarVector q D p (scalarVector q D u (unit (monicPacket q D R S))) :=
  MonicCoefficients.weighted_root_power q p D S u hq hD

#print axioms weighted_root_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
