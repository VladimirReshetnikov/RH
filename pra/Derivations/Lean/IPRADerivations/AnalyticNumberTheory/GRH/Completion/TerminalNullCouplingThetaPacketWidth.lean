import IPRADerivations.Algebra.FiniteAlgebra.Monic.GeneratorRelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.Algebra.PolynomialWords.MonicRemainder

/-! # Changing the projection width of a parameter packet

The generator relation X^D = pU forces every coefficient of the
lower word R of X^D + R to vanish modulo p. The same packet therefore
works at any projection width between one and D.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (MonicCoefficients)
open HeckeColengthSelectedDeterminant (residueWordVector)
open MonicProjection (lowZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem generator_relation (q D R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] generatorPower q D R S D ≐ residueWordVector q D (pneg q (D+D) R) :=
  MonicCoefficients.generator_relation q D R S hq hD hR

theorem packet_low_zero (q p D I R S U V : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    Γ ⊢[PRAAx] lowZero p q D R := by
  unfold lowZero
  ipra_enter [hj] with [packet] using [subst_parameterPacket]
  ipra_scope j sh Δ shifting [q,p,D,R,S,U]
  have hp := le_trans Common.one_le_two packet.andE₁
  have hq := packet.andE₂.andE₁
  have div := packet.andE₂.andE₂.andE₁
  have tail := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have eq := (generator_relation q' D' R' S' hq tail.andE₁ tail.andE₂.andE₁).eqSymm.eqTrans
    tail.andE₂.andE₂.andE₂.andE₁
  exact relation_low_at q' p' D' R' U' j hp (le_trans Common.one_le_two hq) div eq hj

theorem packet_width (q p D I R S U V b : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le b D) :
    Γ ⊢[PRAAx] parameterPacket q p D b R S U V := by
  have tail := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  refine .andI packet.andE₁ (.andI packet.andE₂.andE₁ (.andI packet.andE₂.andE₂.andE₁ ?_))
  refine .andI hb (.andI hD (.andI tail.andE₁ (.andI tail.andE₂.andE₁ ?_)))
  refine .andI ?_ tail.andE₂.andE₂.andE₂
  have low := packet_low_zero _ _ _ _ _ _ _ _ packet
  unfold lowZero at low ⊢
  ipra_enter [hi] with [hD]
  exact low.allOpen.wk.impE (lt_of_lt_of_le hi hD)

#print axioms generator_relation
#print axioms packet_low_zero
#print axioms packet_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
