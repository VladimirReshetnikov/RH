import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.DividedPowers.CurveWeightsMap

/-! # Change of coefficients on the translated curve

Both clearing the factorials and running the recurrence commute
with the coefficient homomorphism. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_translated_y (φ : PTm 2) (p k D R S J r s x d a : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x) :
    Γ ⊢[PRAAx] jetMap φ (succ d) x (translatedCoordinate p k D R S d a) ≐
      translatedCoordinate p k J r s d (inst2 φ a x) := by
  let q := pw p k
  let A := curveHistory q D R S a (coeffZero q D) d
  let B := curveHistory q J r s (inst2 φ a x) (coeffZero q J) d
  refine (jet_map_congr φ _ _ (derivative_map_Y p k D d A).eqSymm).eqTrans ?_
  exact (jet_map_curve_weights_y φ derivativeFactor q D R S J r s x a (coeffZero q D)
    (coeffZero q J) d (pairT p k) hq hD hR hJ hr hom).eqTrans (derivative_map_Y p k J d B)

theorem jet_map_translated_x (φ : PTm 2) (p k D R S J r s x d a : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) D R S (pw p k) J r s x) :
    Γ ⊢[PRAAx] jetMap φ (succ d) x (translatedX p k D R S d a) ≐
      translatedX p k J r s d (inst2 φ a x) := by
  let q := pw p k
  let A := curveHistory q D R S a (coeffZero q D) d
  let B := curveHistory q J r s (inst2 φ a x) (coeffZero q J) d
  refine (jet_map_congr φ _ _ (derivative_map_X p k D d A).eqSymm).eqTrans ?_
  exact (jet_map_curve_weights_x φ derivativeFactor q D R S J r s x a (coeffZero q D)
    (coeffZero q J) d (pairT p k) hq hD hR hJ hr hom).eqTrans (derivative_map_X p k J d B)

#print axioms jet_map_translated_y
#print axioms jet_map_translated_x

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
