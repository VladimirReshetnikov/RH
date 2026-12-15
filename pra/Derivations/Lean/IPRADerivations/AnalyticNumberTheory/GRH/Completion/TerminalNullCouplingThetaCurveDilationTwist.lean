import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveDilationIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.Algebra.DividedPowers.CurveSeriesTwist

/-! # From the filtered dilation to the integral twist

Use the orbit action in the original coefficient ring to recover
the full parameter. The same symmetry speed must satisfy the
theta polynomial test. No upper bound on the degree of the
symmetry action or on the power in the theta formula is needed
beyond the stated truncations. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (curve_series_integral_twist)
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

theorem curve_dilation_twist (p d D I R S V a z f h j m P e u l g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a)
    (seed : Γ ⊢[PRAAx] orbitSeed p (d+d) D R S z I)
    (sym : let q := pw p (d+d)
      let Y := translatedCoordinate p (d+d) D R S d a
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) z Y ≐ evalJet q D R S d (succ d) Y f)
    (gen : Γ ⊢[PRAAx] primitiveResidue p (d+d) D R S z (pred (pw p l)))
    (inv : Γ ⊢[PRAAx] rem (twistExponent p (d+d) d g * j) (pw (pw p (d+d)) (succ d)) ≐ one)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p (d+d)) D R S)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p (d+d)) D one h ≐ h)
    (he : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffScale q D (pred q) e ≐ coeffScale q D two u)
    (balance : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffAdd q D (coeffScale q D p u)
        (coeffMul q D R S (coeffPower q D R S z two) h) ≐ coeffScale q D j h)
    (test :
      let q := pw p (d+d)
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let c : TableContext Γ := ⟨q, D, R, S, d, hq, hD, hR⟩
      curveThetaTest c a (coeffZero q D) z j m P (ofTable c (jetConst q D d e))) :
    let X := MonicBasis.basis (pw p (d+d)) D one
    Γ ⊢[PRAAx] integralTwist p (d+d) D R S d l z g (curveSeries p (d+d) D R S X d a h) := by
  have hk := le_add_right (Γ := Γ) d d
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have div := curve_symmetry_index p d D I R S V a z f hp hd hD hR dil seed sym
  exact curve_series_integral_twist p (d+d) D R S _ d a h z j m P e u l g hp hq hD hR hd hk gen inv
    div hP norm he balance test

#print axioms curve_dilation_twist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
