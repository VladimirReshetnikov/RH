import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedMultiples
import IPRADerivations.Algebra.DividedPowers.ScalarAction
import IPRADerivations.Algebra.FiniteSeries.PrimeCharacter

/-! # Positive scalar actions on the translated coordinate

The scalar can be the prime itself or a lifted residue generator.
The polynomial is computed entirely by operations on outer jets. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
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
open ModularArithmetic (teichmullerPower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_scalar_action (p k D R S d a m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] jetRescale q D R S (succ d) (coeffScalar q D R S m) Y ≐
      evalJet q D R S d (succ d) Y (scalarAction q D R S d a m) :=
  scalar_action_of_multiple _ _ _ _ _ _ _ _ _ hm
    (translated_multiples p k D R S d a (pred m) hp hq hD hR hd)

theorem translated_prime_lift (p k D R S d a w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] neg (dvd p w)) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] jetRescale q D R S (succ d) (primeLift p k D R S w) Y ≐
      evalJet q D R S d (succ d) Y (scalarAction q D R S d a (teichmullerPower p k w)) := by
  have pos : Γ ⊢[PRAAx] le one w := by
    refine Common.one_le_of_pos (.orE (zero_or_succ w) ?_ .hyp0)
    exact .botE _ (hw.wk.impE (dvd_congr Prf.hyp0.eqSymm
      (dvd_congr_left (prime_eq_succ_pred hp).wk.eqSymm (dvd_zero _))))
  exact translated_scalar_action p k D R S d a (teichmullerPower p k w) hp hq hD hR hd
    (pw_one_le pos _)

#print axioms translated_scalar_action
#print axioms translated_prime_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
