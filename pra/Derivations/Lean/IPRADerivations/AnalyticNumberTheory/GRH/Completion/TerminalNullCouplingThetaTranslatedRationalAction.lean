import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeMapRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedCubic
import IPRADerivations.Algebra.DividedPowers.PolynomialMapAction

/-! # A polynomial action on the translated coordinate at any certified speed

Test two differential identities in the source derivative ring, at
one row less than the desired precision. The action at pz is then
computed using ordinary convolution. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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
open DividedPowers.TableRing DividedPowers.OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_rational_action (p k D R S d a z m A B C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero (pw p k) D)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit (pw p k) D R S)
    (h : curvePolynomialCertificate ⟨pw p k, D, R, S, d, hq, hD, hR⟩ a
      (coeffZero (pw p k) D) z m A B C) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] jetRescale q D R S (succ d) z Y ≐
      evalJet q D R S d (succ d) Y (polynomialMapAction q D R S d a m A B C) := by
  intro q Y
  let c : TableContext Γ := ⟨q, D, R, S, d, hq, hD, hR⟩
  let b := coeffZero q D
  let H := curveHistory q D R S a b d
  exact polynomial_map_action c derivativeFactor (pairT p k) a b z m A B C
    (translatedX p k D R S d a) Y (derivative_factor_initial p k hp hq)
    (derivative_product p k D R S (succ d) hp hD) hd (ModularArithmetic.odd_power p k odd)
    (derivative_map_X p k D d H) (derivative_map_Y p k D d H)
    (translated_coordinate_initial p k D R S d a hp hq hD hR hd).andE₁
    (translated_x_polynomial p k D R S d a hp hq hD hR hd) hA hB h

#print axioms translated_rational_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
