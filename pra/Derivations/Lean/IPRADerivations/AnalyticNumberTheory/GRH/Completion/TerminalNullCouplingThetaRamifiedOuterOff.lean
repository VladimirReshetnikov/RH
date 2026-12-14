import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelPower
import IPRADerivations.Algebra.FiniteSeries.RamifiedLogOff

/-! # Projection kills every ramified term outside the two exceptional pairs

The projection of the packet kills the I-th power of its generator.
Taking this element as the quadratic root makes the outer weight vanish
whenever a power of the root remains after the two divisions. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_outer_off (p h D I R S U V N d Y χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p h) p D I R S U V) :
    let ρ := generatorPower (pw p h) D R S I
    Γ ⊢[PRAAx] ramifiedOuterOff projectBody p h D I R S (pairT p I) N d ρ U V Y χ ω := by
  have hom := packet_hom p (pw p h) D I R S U V packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨pos,hq,div,_,hi,hD,hR,_,root,_⟩
  refine jet_map_ramified_outer_off _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp h₃
    (le_trans Common.one_le_two hD) hom ?_
  exact (project_body _ _ _).eqTrans (project_generator_power _ _ _ _ _ _ _ pos hq div hi hD hR root)

#print axioms ramified_outer_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
