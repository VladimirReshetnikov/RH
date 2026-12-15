import IPRADerivations.Algebra.FiniteAlgebra.Monic.GeneratorRelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPacketWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem generator_vector (q F S B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) :
    Γ ⊢[PRAAx] generatorPower q F (generatorRelation q F B) S F ≐ scalarVector q F one B := by
  have pos := le_trans Common.one_le_two hq
  exact (generator_relation _ _ _ _ hq hF (generator_relation_lt _ _ _ pos)).eqTrans
    (decode_generator_relation _ _ _ pos)

#print axioms generator_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
