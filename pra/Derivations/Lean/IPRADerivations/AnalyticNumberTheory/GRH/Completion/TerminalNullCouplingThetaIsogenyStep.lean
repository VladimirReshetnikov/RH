import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaIsogenyEquation
import IPRADerivations.Algebra.FiniteSeries.IsogenyStep

/-! # Apply the dilation theorem to a parameter packet -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem isogeny_step (p d D I R S U V P K A E j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p (d+d)) p D I R S P K)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E)
    (high : Γ ⊢[PRAAx] le one j) (hj : Γ ⊢[PRAAx] lt j d)
    (prior : let q := pw p (d+d)
      Γ ⊢[PRAAx] sameThrough A (jetDilation q D (succ d) p (dividedParameter q p D d A)) j) :
    let q := pw p (d+d)
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] vectorMultiple D (pw p (succ j)) (entry A (succ j)) ⋏
      entry (projectJet p I (succ d) Y) (succ j) ≐
        entry (projectJet p I (succ d) (evalJet q D R S d (succ d) Y E)) (succ j) :=
  isogeny_step_of_reduction p d D I R S zero zero P K _ A E j hp
    (packet_isogeny_reduction _ _ _ _ _ _ _ _ _ _ packet factor) eq high hj prior

theorem isogeny_dilation (p d D I R S U V P K A E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (factor : Γ ⊢[PRAAx] isogenyFactor (pw p (d+d)) p D I R S P K)
    (eq : Γ ⊢[PRAAx] isogenyEquation (pw p (d+d)) p D R S d P A E) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] A ≐ jetDilation q D (succ d) p (dividedParameter q p D d A) :=
  isogeny_dilation_of_reduction p d D I R S zero zero P K _ A E hp
    (packet_isogeny_reduction _ _ _ _ _ _ _ _ _ _ packet factor) eq

#print axioms isogeny_step
#print axioms isogeny_dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
