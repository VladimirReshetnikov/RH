import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveDilationIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSymmetryDescent

/-! # Recover divisibility downstairs from a symmetry upstairs

Descend only the coordinate change. The generator and its action
can stay in the extension even when the filtered dilation has been
proved in the base algebra. -/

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
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_index_descent (φ ψ : PTm 2) (p d D I R S V a J r s x y Z f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a)
    (split : Γ ⊢[PRAAx] splitCoeffMap φ ψ (pw p (d+d)) D R S J r s x y)
    (lin : Γ ⊢[PRAAx] coeffLinear φ ψ (pw p (d+d)) D R S J r s x y)
    (seed : Γ ⊢[PRAAx] orbitSeed p (d+d) J r s Z I)
    (sym : let q := pw p (d+d)
      let Y := jetMap φ (succ d) x (translatedCoordinate p (d+d) D R S d a)
      Γ ⊢[PRAAx] jetRescale q J r s (succ d) Z Y ≐ evalJet q J r s d (succ d) Y f) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    Γ ⊢[PRAAx] indexDivisible p D (succ d)
      (jetRescale q D R S (succ d) X (translatedCoordinate p (d+d) D R S d a)) := by
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have init := translated_coordinate_initial p (d+d) D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p (d+d) D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p (d+d) D R S d a hq hD hR
  unfold splitCoeffMap at split
  ipra_rcases split as ⟨hJ,hr,hom,ret,_⟩
  have change := orbit_descent φ ψ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hJ hr hD hR hom ret lin
    hd seed.andE₁ seed.andE₂.andE₁ seed.andE₂.andE₂ init.andE₁ init.andE₂ div fix sym
  exact curve_dilation_index p d D I R S V a _ hp hd hD hR dil change.andE₁ change.andE₂

#print axioms curve_index_descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
