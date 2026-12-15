import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyStep
import IPRADerivations.Algebra.FiniteSeries.IsogenyCongruence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScale

/-! # A computed lift of the parameter equation

Divide the rescaled series degree by degree and compute the error in
the kernel of projection. Neither series is an input to the theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isogenyError (q p D I R S V d Y m : PTm n) :=
  parameterJet q p D I R S V (succ d) Y
    (jetAdd q D (succ d) (indeterminateJet q D R S (succ d)) (jetPower q D R S (succ d) Y m))

theorem isogeny_parameter (p d D I R S U V P K A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p (d+d)) p D I R S P K)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (hm : Γ ⊢[PRAAx] le two m)
    (red : Γ ⊢[PRAAx] projectJet p I (succ d) E ≐
      jetMonomial p I (succ d) m (unit (monicPacket p I zero zero))) :
    let q := pw p (d+d)
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] parameterEquation q D I R S d Y (isogenyError q p D I R S V d Y m) m := by
  intro q Y
  let Z := jetAdd q D (succ d) (indeterminateJet q D R S (succ d)) (jetPower q D R S (succ d) Y m)
  have data := packet_isogeny_reduction _ _ _ _ _ _ _ _ _ _ packet factor
  have answer := isogeny_parameter_congruence _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hd data eq hm red
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨pos,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have h := le_trans Common.one_le_two hq
  have norm := divided_parameter_normal q p D d A h
  have lift := kernel_jet q p D I R S U V (succ d) Y Z hq (le_trans Common.one_le_two pos)
    div dim hi hR root inv answer.andE₂
  refine .andI answer.andE₁ (norm.eqSymm.eqTrans (Prf.eqTrans ?_ lift))
  exact (jet_scale_succ q D (succ d) zero Y h).eqTrans
    (jet_add_congr _ _ _ (jet_scale_zero _ _ _ _ h) norm)

#print axioms isogeny_parameter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
