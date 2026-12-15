import IPRADerivations.Algebra.DividedPowers.CurveCoordinate
import IPRADerivations.Algebra.DividedPowers.TranslatedInitial
import IPRADerivations.Algebra.FiniteSeries.FilteredDilation
import IPRADerivations.Algebra.FiniteSeries.UnivariateDivision
import IPRADerivations.Algebra.FiniteSeries.OrbitCoordinate
import IPRADerivations.Algebra.FiniteSeries.OrbitDescent
import IPRADerivations.Algebra.FiniteSeries.OrbitSeed
import IPRADerivations.Algebra.FiniteSeries.TwistDescent

/-! # Index divisibility before filtering

Restore the power of X lost in the shifted rescaling. The inverse
coordinate change then gives index divisibility of the translated
parameter. The change can come from a symmetry over an extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Coefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_dilation_index_at (p k d D I R S X W a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (dil : let q := pw p k
      Γ ⊢[PRAAx] shiftRescale q D R S (succ d) X (curveParameter p k D I R S d a) ≐
        jetDilation q D (succ d) p W)
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p k
    Γ ⊢[PRAAx] indexDivisible p D (succ d)
      (jetRescale q D R S (succ d) X (translatedCoordinate p k D R S d a)) := by
  intro q
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  let Y := translatedCoordinate p k D R S d a
  have eq := filtered_coordinate_dilation q D R S d I Y E X p W hq hD hR hd
    (translated_coordinate_fixed p k D R S d a hq hD hR)
    (translated_coordinate_initial p k D R S d a hp hq hD hR hd).andE₁ he change dil
  ipra_rw [eq.eqSymm] using [subst_indexDivisible]
  exact index_divisible_dilation _ _ _ _ _ hp hk

theorem curve_symmetry_index_at (p k d D I R S X W a z f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (dil : let q := pw p k
      Γ ⊢[PRAAx] shiftRescale q D R S (succ d) X (curveParameter p k D I R S d a) ≐
        jetDilation q D (succ d) p W)
    (seed : Γ ⊢[PRAAx] orbitSeed p k D R S z I)
    (sym : let q := pw p k
      let Y := translatedCoordinate p k D R S d a
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) z Y ≐ evalJet q D R S d (succ d) Y f) :
    let q := pw p k
    Γ ⊢[PRAAx] indexDivisible p D (succ d)
      (jetRescale q D R S (succ d) X (translatedCoordinate p k D R S d a)) := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have init := translated_coordinate_initial p k D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p k D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  have change := orbit_coordinate _ _ _ _ _ _ _ _ _ _ _ hq hD hR hd seed.andE₁
    seed.andE₂.andE₁ seed.andE₂.andE₂ init.andE₁ init.andE₂ div fix sym
  exact curve_dilation_index_at p k d D I R S X W a _ hp hd hk hD hR dil change.andE₁ change.andE₂

theorem curve_index_descent_at (φ ψ : PTm 2) (p k d D I R S X W a J r s x y Z f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (dil : let q := pw p k
      Γ ⊢[PRAAx] shiftRescale q D R S (succ d) X (curveParameter p k D I R S d a) ≐
        jetDilation q D (succ d) p W)
    (split : Γ ⊢[PRAAx] splitCoeffMap φ ψ (pw p k) D R S J r s x y)
    (lin : Γ ⊢[PRAAx] coeffLinear φ ψ (pw p k) D R S J r s x y)
    (seed : Γ ⊢[PRAAx] orbitSeed p k J r s Z I)
    (sym : let q := pw p k
      let Y := jetMap φ (succ d) x (translatedCoordinate p k D R S d a)
      Γ ⊢[PRAAx] jetRescale q J r s (succ d) Z Y ≐ evalJet q J r s d (succ d) Y f) :
    let q := pw p k
    Γ ⊢[PRAAx] indexDivisible p D (succ d)
      (jetRescale q D R S (succ d) X (translatedCoordinate p k D R S d a)) := by
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd hk))
  have init := translated_coordinate_initial p k D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p k D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  unfold splitCoeffMap at split
  ipra_rcases split as ⟨hJ,hr,hom,ret,_⟩
  have change := orbit_descent φ ψ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hJ hr hD hR hom ret lin
    hd seed.andE₁ seed.andE₂.andE₁ seed.andE₂.andE₂ init.andE₁ init.andE₂ div fix sym
  exact curve_dilation_index_at p k d D I R S X W a _ hp hd hk hD hR dil change.andE₁ change.andE₂

#print axioms curve_dilation_index_at
#print axioms curve_symmetry_index_at
#print axioms curve_index_descent_at

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
