import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyStep
import IPRADerivations.Algebra.FiniteSeries.IsogenyResidue

/-! # The parameter equation in the residue algebra

The endomorphism supplies the nonlinear tail. Reduction gives
Y = z + Y^m with unit tangent, including when m exceeds the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isogeny_residue (p d D I R S U V P K A E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p (d+d)) p D I R S P K)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (hm : Γ ⊢[PRAAx] le two m)
    (red : Γ ⊢[PRAAx] projectJet p I (succ d) E ≐
      jetMonomial p I (succ d) m (unit (monicPacket p I zero zero))) :
    let q := pw p (d+d)
    let Y := dividedParameter q p D d A
    let B := projectJet p I (succ d) Y
    Γ ⊢[PRAAx] jetVanish q D (succ d) Y one ⋏
      B ≐ jetAdd p I (succ d) (indeterminateJet p I zero zero (succ d))
        (jetPower p I zero zero (succ d) B m) :=
  isogeny_residue_of_reduction p d D I R S zero zero P K _ A E m hp hd
    (packet_isogeny_reduction _ _ _ _ _ _ _ _ _ _ packet factor) eq hm red

#print axioms isogeny_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
