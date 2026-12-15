import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalarCurve
import IPRADerivations.Algebra.FiniteSeries.OrbitCoordinate
import IPRADerivations.Algebra.FiniteSeries.OrbitSeed

/-! # The filtered parameter from one symmetry of the translated coordinate

The original endomorphism f and the polynomial g for the action
of a generator play different roles. Only f is tested after
reduction. The coordinate polynomial is computed by averaging g. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open TerminalJetExponential (inertDegree inert_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarCurveAction (p k D I R S d a P b f : PTm n) :=
  let q := pw p k
  let Y := translatedCoordinate p k D R S d a
  let reduced := projectJet p I (succ d) f
  jetRescale q D R S (succ d) P Y ≐ evalJet q D R S d (succ d) Y f ⋏
    (lt (succ I) (succ d) ⟶ jetVanish p I (succ d) reduced (succ I) ⋏
      entry reduced (succ I) ≐ actionScalar p I zero zero b)

theorem curve_symmetry (p k D I R S d a P b f Z g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d)
    (seed : Γ ⊢[PRAAx] orbitSeed p k D R S Z I)
    (sym : let q := pw p k
      let Y := translatedCoordinate p k D R S d a
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) Z Y ≐ evalJet q D R S d (succ d) Y g)
    (act : Γ ⊢[PRAAx] scalarCurveAction p k D I R S d a P b f) :
    let E := orbitCoordinate (pw p k) D R S d Z g I (primePowerInverse p k I)
    Γ ⊢[PRAAx] scalarCurveData p k D I R S d a P b E f := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have init := translated_coordinate_initial p k D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p k D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  have change := orbit_coordinate _ _ _ _ _ _ _ _ _ _ _ hq hD hR hd seed.andE₁
    seed.andE₂.andE₁ seed.andE₂.andE₂ init.andE₁ init.andE₂ div fix sym
  exact .andI change.andE₁ (.andI change.andE₂ act)

#print axioms curve_symmetry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
