import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedVelocity
import IPRADerivations.Algebra.DividedPowers.OrdinaryEulerVelocity
import IPRADerivations.Algebra.FiniteSeries.JetEulerRescale

/-! # Euler equation for the projected curve parameter

At full jet precision the Euler velocity is p z B(T).
Rescaling by X replaces z by X z, with no division by p or X. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_velocity_euler (p k D I R S d a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (hI : Γ ⊢[PRAAx] le one I) (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let T := curveParameter p k D I R S d a
    let B := projectedVelocity q D I R S d a E
    let z := indeterminateJet q D R S (succ d)
    Γ ⊢[PRAAx] jetEuler q D (succ d) T ≐ jetScale q D (succ d) p
      (jetMul q D R S (succ d) z (evalJet q D R S d (succ d) T B)) :=
  jet_euler_eval_velocity _ _ _ _ _ _ _ _ hq hD hR
    (projected_velocity_derivative _ _ _ _ _ _ _ _ _ hp hq hD hR hd hI he change)

theorem projected_velocity_rescale (p k D I R S d a E X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) (hd : Γ ⊢[PRAAx] le one d)
    (hI : Γ ⊢[PRAAx] le one I) (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let T := curveParameter p k D I R S d a
    let B := projectedVelocity q D I R S d a E
    let Z := jetAct q D R S (succ d) X (indeterminateJet q D R S (succ d))
    let Y := jetRescale q D R S (succ d) X T
    Γ ⊢[PRAAx] jetEuler q D (succ d) Y ≐
      jetMul q D R S (succ d) (jetScale q D (succ d) p Z) (evalJet q D R S d (succ d) Y B) :=
  jet_euler_rescale_velocity _ _ _ _ _ _ _ _ _ _ hq hD hR
    (projected_velocity_euler _ _ _ _ _ _ _ _ _ hp hq hD hR hd hI he change)

#print axioms projected_velocity_euler
#print axioms projected_velocity_rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
