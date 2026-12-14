import IPRADerivations.Algebra.FiniteSeries.FrobeniusProjection
import IPRADerivations.Algebra.FiniteSeries.FrobeniusProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaHalfDouble
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCancellation

/-! The residue of the one-curve exponent from its two projected equations.

The inputs Y and E are independent tables. In the ramified case the
second equation counts E twice on the quadratic block and once above
it. Both sides vanish on earlier blocks for an exponent of order two.
The derivation of these equations from a normalized curve is separate. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_exponent (p F R S N A Y L E T a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hA : Γ ⊢[PRAAx] jetVanish p F N A a) (hY : Γ ⊢[PRAAx] jetVanish p F N Y a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p T))
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y (pw p two)))
    (factor : Γ ⊢[PRAAx] E ≐ jetAct p F R S N L (jetPower p F R S N Y (succ p))) :
    Γ ⊢[PRAAx] E ≐ jetAct p F R S N L (gapRows p F R S N A p two T) :=
  factor.eqTrans (jet_act_congr _ _ _ _ _ (.eqRefl _)
    (frobenius_odd_gaps _ _ _ _ _ _ _ _ _ hp hF hR hA hY endAt eqn))

theorem ramified_exponent (p F R S N A Y L E t a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hA : Γ ⊢[PRAAx] jetVanish p F N A a) (hY : Γ ⊢[PRAAx] jetVanish p F N Y a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p (succ t)))
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd p F N (jetPower p F R S N A one) (jetPower p F R S N Y p))
    (top : Γ ⊢[PRAAx] jetBound p F N (jetPower p F R S N A two) (a+a+a))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (factor : Γ ⊢[PRAAx] doubleBelow p F N E (jetAct p F R S N L (jetMul p F R S N Y Y)) (a+a+a))
    (norm : Γ ⊢[PRAAx] jetAdd p F N (jetZero p F N) E ≐ E) :
    Γ ⊢[PRAAx] E ≐ jetAct p F R S N L (ramifiedSeries p F R S N A p t) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have sol := frobenius_single_step _ _ _ _ _ _ _ _ _ hp hF hR hY endAt eqn
  have square := (jet_mul_congr _ _ _ _ _ sol sol).eqTrans
    (ramified_square _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR pos hA endAt odd)
  have recover := frobenius_projection _ _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR hp.andE₁
    hA hY top eqn factor norm (half_double _ _ _ _ pos odd norm)
  refine jet_cancel_left _ _ _ (jetAct p F R S N L (headHalf p F R S N A)) _ _
    pos norm (jet_zero_add_act _ _ _ _ _ _ _ pos) ?_
  exact recover.eqTrans ((jet_act_congr _ _ _ _ _ (.eqRefl _) square).eqTrans
    (jet_act_add _ _ _ _ _ _ _ _ pos))

#print axioms inert_exponent
#print axioms ramified_exponent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
