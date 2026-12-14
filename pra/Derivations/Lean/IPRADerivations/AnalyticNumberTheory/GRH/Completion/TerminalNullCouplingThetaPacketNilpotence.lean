import IPRADerivations.Algebra.FiniteSeries.ParameterNilpotence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket

/-! # Nilpotence in the kernel of projection

The kernel consists of multiples of X^I. For the inert width I = D
this costs k factors, and for the ramified width D = 2I it costs 2k.
The bound D*k works for any positive width. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (coeff_power_factor_zero coeff_parameter_nilpotent)
open HeckeColengthResidueSums (scalarVector)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packet_nilpotent_of_le (p k D I R S U V N t : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (z : Γ ⊢[PRAAx] scalarVector p I one N ≐ digitRows p I zero)
    (bound : Γ ⊢[PRAAx] le (D*k) (I*t)) :
    Γ ⊢[PRAAx] monicPower (pw p k) D R S N t ≐ digitRows (pw p k) D zero := by
  let q := pw p k
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have hD := le_trans Common.one_le_two dim
  have nil := coeff_parameter_nilpotent p k D R S (MonicBasis.basis q D one) D U hq hD hR root
  have lift := kernel_lift q p D I R S U V N (digitRows q D zero)
    hq (le_trans Common.one_le_two hp) div dim hi hR root inv
    (z.eqTrans (project_zero p q D I hi).eqSymm)
  have factor := lift.eqTrans (zero_add_product _ _ _ _ _ _ (le_trans Common.one_le_two hq))
  exact coeff_power_factor_zero q D R S (MonicBasis.basis q D one)
    (parameterQuotient q p D I R S V N (digitRows q D zero)) N I (D*k) t hq hD hR nil factor bound

theorem packet_nilpotent (p k D I R S U V N : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (z : Γ ⊢[PRAAx] scalarVector p I one N ≐ digitRows p I zero) :
    Γ ⊢[PRAAx] monicPower (pw p k) D R S N (D*k) ≐ digitRows (pw p k) D zero := by
  have lo := packet.andE₂.andE₂.andE₂.andE₁
  exact packet_nilpotent_of_le _ _ _ _ _ _ _ _ _ _ packet z
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (D*k) lo))

#print axioms packet_nilpotent_of_le
#print axioms packet_nilpotent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
