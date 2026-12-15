import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRow
import IPRADerivations.Algebra.FiniteSeries.IsogenyCoefficient

/-! # Specialize the isogeny reduction to a parameter packet -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

#print axioms packet_isogeny_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
