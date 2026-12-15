import IPRADerivations.Algebra.DividedPowers.TranslatedFrobeniusAction
import IPRADerivations.Algebra.FiniteSeries.OrbitCoordinate
import IPRADerivations.Algebra.FiniteSeries.OrbitSeed

/-! # The filtered translated coordinate from an orbit

Normalize the projection to the desired congruence class using one
symmetry. The projected action test is independent of that symmetry. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scalarCurveData (p k D I R S d a P b E f : PTm n) :=
  let q := pw p k
  let z := translatedCoordinate p k D R S d a
  jetVanish q D (succ d) E two ⋏
    curveParameter p k D I R S d a ≐
      evalJet q D R S d (succ d) z (coordinateGenerator q D R S d E) ⋏
    scalarCurveAction p k D I R S d a P b f

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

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

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
