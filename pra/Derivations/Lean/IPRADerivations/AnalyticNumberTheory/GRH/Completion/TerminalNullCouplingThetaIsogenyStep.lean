import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRow
import IPRADerivations.Algebra.FiniteSeries.IsogenyStep

/-! # Apply the dilation theorem to a parameter packet -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries (isogenyEquation subst_isogenyEquation
  dividedParameter subst_dividedParameter)

theorem packet_isogeny_reduction (p k D I R S U V P K : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p k) p D I R S P K) :
    Γ ⊢[PRAAx] isogenyReduction (pw p k) p D I R S zero zero P K (D*k) := by
  have nil := packet_nilpotent _ _ _ _ _ _ _ _ _ packet factor.andE₁
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,hD,hR,_,_,_⟩
  unfold isogenyReduction
  exact .andI hq (.andI (le_trans Common.one_le_two hD) (.andI hR (.andI div
    (.andI lo (.andI hi (.andI (pw_one_le (le_trans Common.one_le_two hp) I)
      (.andI hom (.andI factor.andE₁ (.andI factor.andE₂ nil)))))))))

theorem isogeny_dilation (p d D I R S U V P K A E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p (d+d)) p D I R S P K)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] A ≐ jetDilation q D (succ d) p (dividedParameter q p D d A) :=
  isogeny_dilation_of_reduction p d D I R S zero zero P K _ A E hp
    (packet_isogeny_reduction _ _ _ _ _ _ _ _ _ _ packet factor) eq

#print axioms packet_isogeny_reduction
#print axioms isogeny_dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
