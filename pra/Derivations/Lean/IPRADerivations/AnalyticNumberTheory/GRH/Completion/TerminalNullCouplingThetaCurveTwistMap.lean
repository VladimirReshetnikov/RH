import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveIndexDescent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateCurve
import IPRADerivations.Algebra.DividedPowers.CurveIndexMap
import IPRADerivations.Algebra.DividedPowers.CurveSeriesMap
import IPRADerivations.Algebra.DividedPowers.CurveSeriesTwist

/-! # Integral twist on the image of the base curve series

Descend the coordinate change to recover divisibility over the
base algebra, then transport the dilation and the actual series
to the extension where the generator acts. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (jet_map_curve_index jet_map_curve_series curve_series_integral_twist)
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

theorem curve_twist_map (φ ψ : PTm 2) (p d D I R S V a J r s x y Z f h j m P e u l g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a)
    (split : Γ ⊢[PRAAx] splitCoeffMap φ ψ (pw p (d+d)) D R S J r s x y)
    (lin : Γ ⊢[PRAAx] coeffLinear φ ψ (pw p (d+d)) D R S J r s x y)
    (seed : Γ ⊢[PRAAx] orbitSeed p (d+d) J r s Z I)
    (sym : let q := pw p (d+d)
      let Y := jetMap φ (succ d) x (translatedCoordinate p (d+d) D R S d a)
      Γ ⊢[PRAAx] jetRescale q J r s (succ d) Z Y ≐ evalJet q J r s d (succ d) Y f)
    (gen : Γ ⊢[PRAAx] primitiveResidue p (d+d) J r s Z (pred (pw p l)))
    (inv : Γ ⊢[PRAAx] rem (twistExponent p (d+d) d g * j) (pw (pw p (d+d)) (succ d)) ≐ one)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p (d+d)) J r s)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p (d+d)) J one (inst2 φ h x) ≐ inst2 φ h x)
    (he : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffScale q J (pred q) e ≐ coeffScale q J two u)
    (balance : let q := pw p (d+d)
      let H := inst2 φ h x
      Γ ⊢[PRAAx] coeffAdd q J (coeffScale q J p u)
        (coeffMul q J r s (coeffPower q J r s Z two) H) ≐ coeffScale q J j H)
    (test :
      let q := pw p (d+d)
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let c : TableContext Γ := ⟨q, J, r, s, d, hq, split.andE₁, split.andE₂.andE₁⟩
      curveThetaTest c (inst2 φ a x) (coeffZero q J) Z j m P (ofTable c (jetConst q J d e))) :
    let X := MonicBasis.basis (pw p (d+d)) D one
    Γ ⊢[PRAAx] integralTwist p (d+d) J r s d l Z g
      (jetMap φ (succ d) x (curveSeries p (d+d) D R S X d a h)) := by
  intro X
  have hk := le_add_right (Γ := Γ) d d
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have hJ := split.andE₁
  have hr := split.andE₂.andE₁
  have hom := split.andE₂.andE₂.andE₁
  have base := curve_index_descent φ ψ p d D I R S V a J r s x y Z f hp hd hD hR dil split lin seed sym
  have div := jet_map_curve_index φ p (d+d) D R S J r s x X d a hp hk hq hD hR hJ hr hom base
  ipra_rw [jet_map_curve_series φ p (d+d) D R S J r s x X d a h hq hD hR hJ hr hom]
    using [subst_integralTwist]
  exact curve_series_integral_twist p (d+d) J r s _ d _ _ Z j m P e u l g hp hq hJ hr hd hk gen inv
    div hP norm he balance test

#print axioms curve_twist_map

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
