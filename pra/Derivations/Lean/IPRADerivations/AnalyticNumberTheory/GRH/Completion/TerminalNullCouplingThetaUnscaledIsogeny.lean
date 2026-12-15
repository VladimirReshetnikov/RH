import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyStep
import IPRADerivations.Algebra.FiniteSeries.UnscaledIsogeny

/-! # Specialize isogeny rescaling to the generator of the packet -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries (endomorphismTail endomorphismSeries)

def unscaledIsogeny (q p D I R S d P J T m b W : PTm n) :=
  unscaledIsogenyAt q p D I R S d (MonicBasis.basis q D one) P J T m b W

def scaledEndomorphism (q D R S N J m b W : PTm n) :=
  scaledEndomorphismAt q D R S N (MonicBasis.basis q D one) J m b W

theorem unscaled_isogeny (q p D I R S U V d P J T m b W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (data : Γ ⊢[PRAAx] unscaledIsogeny q p D I R S d P J T m b W) :
    let N := succ d
    let A := shiftRescale q D R S N (MonicBasis.basis q D one) T
    let E := scaledEndomorphism q D R S N J m b W
    Γ ⊢[PRAAx] isogenyEquation q p D R S d P A E ⋏
      projectJet p I N E ≐ jetMonomial p I N m (unit (monicPacket p I zero zero)) := by
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,_,hi,dim,hR,_,root,_⟩
  have kill := MonicCoefficients.project_generator_power p q D I R S U hp hq div hi dim hR root
  exact unscaled_isogeny_at q p D I R S I zero zero d (MonicBasis.basis q D one) P J T m b W
    hd (le_trans Common.one_le_two hp) hq (le_trans Common.one_le_two dim) hR hom kill data

#print axioms unscaled_isogeny

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
