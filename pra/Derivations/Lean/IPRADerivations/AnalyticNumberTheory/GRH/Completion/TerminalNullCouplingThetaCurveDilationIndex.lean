import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveResidueEquation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSymmetry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateDivision
import IPRADerivations.Algebra.FiniteSeries.FilteredDilation

/-! # Recover the rescaled parameter before the orbit projection

The shifted series in the dilation result has lost one power
of X. Restore it by multiplication, then substitute the inverse
of the coordinate generator. This proves index divisibility
of the original translated parameter at pX. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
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

theorem curve_dilation_index (p d D I R S V a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    Γ ⊢[PRAAx] indexDivisible p D (succ d)
      (jetRescale q D R S (succ d) X (translatedCoordinate p (d+d) D R S d a)) := by
  intro q X
  have hk := le_add_right (Γ := Γ) d d
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  let Y := translatedCoordinate p (d+d) D R S d a
  let T := curveParameter p (d+d) D I R S d a
  let W := dividedParameter q p D d (shiftRescale q D R S (succ d) X T)
  have eq := filtered_coordinate_dilation q D R S d I Y E X p W hq hD hR hd
    (translated_coordinate_fixed p (d+d) D R S d a hq hD hR)
    (translated_coordinate_initial p (d+d) D R S d a hp hq hD hR hd).andE₁ he change dil.andE₁
  ipra_rw [eq.eqSymm] using [subst_indexDivisible]
  exact index_divisible_dilation _ _ _ _ _ hp hk

theorem curve_symmetry_index (p d D I R S V a z f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (dil : Γ ⊢[PRAAx] curveDilation p d D I R S V a)
    (seed : Γ ⊢[PRAAx] orbitSeed p (d+d) D R S z I)
    (sym : let q := pw p (d+d)
      let Y := translatedCoordinate p (d+d) D R S d a
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) z Y ≐ evalJet q D R S d (succ d) Y f) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    Γ ⊢[PRAAx] indexDivisible p D (succ d)
      (jetRescale q D R S (succ d) X (translatedCoordinate p (d+d) D R S d a)) := by
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have init := translated_coordinate_initial p (d+d) D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p (d+d) D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p (d+d) D R S d a hq hD hR
  have change := orbit_coordinate _ _ _ _ _ _ _ _ _ _ _ hq hD hR hd seed.andE₁
    seed.andE₂.andE₁ seed.andE₂.andE₂ init.andE₁ init.andE₂ div fix sym
  exact curve_dilation_index p d D I R S V a _ hp hd hD hR dil change.andE₁ change.andE₂

#print axioms curve_dilation_index
#print axioms curve_symmetry_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
