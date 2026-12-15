import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.FiniteAlgebra.Monic.GeneratorRelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (MonicCoefficients)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem generator_vector (q F S B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) :
    Γ ⊢[PRAAx] generatorPower q F (generatorRelation q F B) S F ≐ scalarVector q F one B :=
  MonicCoefficients.generator_vector q F S B hq hF

#print axioms generator_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
