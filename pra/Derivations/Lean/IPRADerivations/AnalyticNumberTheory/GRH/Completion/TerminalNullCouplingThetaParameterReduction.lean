import IPRADerivations.Algebra.FiniteSeries.LinearFrobeniusUnique
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectEquations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket

/-! # Reduction of the rescaled parameter of a single curve

The high precision equation has an error divisible by the parameter
ideal. After projection the equation determines the entire jet. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem parameter_reduction (p q D I R S U V d e Y W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (he : Γ ⊢[PRAAx] le one e) (low : Γ ⊢[PRAAx] jetVanish q D (succ d) Y one)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd q D (succ d)
      (jetAdd q D (succ d) (indeterminateJet q D R S (succ d))
        (jetPower q D R S (succ d) Y (pw p e)))
      (jetAct q D R S (succ d) (generatorPower q D R S I) W)) :
    Γ ⊢[PRAAx] projectJet p I (succ d) Y ≐
      linearFrobeniusSeries p I zero zero d (unit (monicPacket p I zero zero)) e := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨pos,hq,div,hi,hI,hD,hR,zeroR,root,_⟩
  have hom := projection_hom p q D I R S zero pos hq div hi hI hR zeroR
  have monic := pw_one_le (le_trans Common.one_le_two pos) I
  exact linear_frobenius_unique p I zero zero d e _ hp hi monic he
    (jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom low)
    (project_parameter _ _ _ _ _ _ _ _ _ _ _ _ pos hq div hi hI hD hR zeroR root eq)

#print axioms parameter_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
