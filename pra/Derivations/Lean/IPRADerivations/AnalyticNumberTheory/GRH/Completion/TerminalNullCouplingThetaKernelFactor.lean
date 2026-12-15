import IPRADerivations.Algebra.FiniteSeries.MonicCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeparate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPiece

/-! # Remove a generator power at the cost of one factor of p

A factor complementary to X^b multiplies X^b to p times the unit.
Apply this to an arbitrary input, retaining the normalization imposed
by the scalar action on packed codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (MonicCoefficients)
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem replace_generator_factor (q p D b R S U V c A B : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D b R S U V)
    (eq : let C := generatorPower q D R S b
      Γ ⊢[PRAAx] scalarVector q D c (monicMul q D R S C A) ≐
        scalarVector q D c (monicMul q D R S C B)) :
    Γ ⊢[PRAAx] scalarVector q D (c*p) A ≐ scalarVector q D (c*p) B := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,hq,_,_,hb,hD,hR,_,root,inv⟩
  exact MonicCoefficients.replace_generator_factor q p D b R S (MonicBasis.basis q D one) U V c A B
    hq (le_trans Common.one_le_two hD) hR hb root inv eq

#print axioms replace_generator_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
