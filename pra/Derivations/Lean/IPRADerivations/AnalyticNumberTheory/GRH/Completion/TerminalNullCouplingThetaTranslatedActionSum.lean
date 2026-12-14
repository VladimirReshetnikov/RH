import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedAddition
import IPRADerivations.Algebra.DividedPowers.PointActionSum

/-! # Addition of actions on the translated parameter

The inputs are two equations for Y. The same cubic iteration
recovers both missing X coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.OrdinaryRing DividedPowers.Euler

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_action_sum (p k D R S d a r s f g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (act :
      let q := pw p k
      let Y := translatedCoordinate p k D R S d a
      let val := evalJet q D R S d (succ d) Y
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) r Y ≐ val f ⋏ jetRescale q D R S (succ d) s Y ≐ val g) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    let U := cubicIteration q D R S d a d
    Γ ⊢[PRAAx] jetRescale q D R S (succ d) (coeffAdd q D r s) Y ≐
      evalJet q D R S d (succ d) Y (sumAction q D R S d a U f g) := by
  intro q Y U
  have init := cleared_curve_initial p k D R S a (coeffZero q D) d hp hq hD hR
  have hx : Γ ⊢[PRAAx] entry (translatedX p k D R S d a) zero ≐ coeffZero q D :=
    (sequence_decode readX (Common.lt_succ_of_le (zero_le d))).eqTrans (readX_row init)
  exact sum_action ⟨q, D, R, S, d, hq, hD, hR⟩ a (translatedX p k D R S d a) Y U r s f g
    (translated_coordinate_initial p k D R S d a hp hq hD hR hd).andE₁ hx
    (translated_x_polynomial p k D R S d a hp hq hD hR hd) act.andE₁ act.andE₂
    (translated_addition p k D R S d a r s hp hq hD hR)

#print axioms translated_action_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
