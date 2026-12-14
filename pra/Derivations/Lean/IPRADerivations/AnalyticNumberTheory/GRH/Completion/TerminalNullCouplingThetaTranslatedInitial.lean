import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveDivisibility

/-! # Initial term and divisibility before taking a congruence class

Use the derivative table itself to obtain the hypotheses for
normalizing the outer polynomial after averaging. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_coordinate_initial (p k D R S d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] jetVanish q D (succ d) Y one ⋏ entry Y one ≐ coeffScale q D p (coeffUnit q D R S) := by
  intro q Y
  have init := cleared_curve_initial p k D R S a (coeffZero q D) d hp hq hD hR
  have first := cleared_y_tangent p k D R S a (coeffZero q D) d hp hq hD hR (scalar_zero_vec _ _ _) hd
  refine .andI (jet_vanish_of_constant _ _ _ _ ?_) ((sequence_decode readY (Common.succ_le_succ hd)).eqTrans first)
  exact (sequence_decode readY (Common.lt_succ_of_le (zero_le d))).eqTrans (readY_row init)

theorem translated_coordinate_divisible (p k D R S d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) :
    Γ ⊢[PRAAx] jetDivisible (pw p k) D p (succ d) (translatedCoordinate p k D R S d a) := by
  have init := cleared_curve_initial p k D R S a (coeffZero (pw p k) D) d hp hq hD hR
  unfold translatedCoordinate
  refine jet_divisible_of_positive _ _ _ _ _ ?_ ?_
  · refine jet_vanish_of_constant _ _ _ _ ?_
    exact (sequence_decode readY (Common.lt_succ_of_le (zero_le d))).eqTrans (readY_row init)
  · ipra_enter [hi,pos] with [hp] using
      [subst_prime,subst_sequence,subst_clearedCurve,subst_coeffZero,subst_coeffDivisible,pw]
    ipra_rw [sequence_decode readY hi] using [subst_coeffDivisible]
    exact cleared_y_divisible _ _ _ _ _ _ _ _ _ hp pos (Common.le_of_lt_succ hi)

#print axioms translated_coordinate_initial
#print axioms translated_coordinate_divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
