import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedActionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTranslatedScalarAction
import IPRADerivations.Algebra.DividedPowers.LinearAction
import IPRADerivations.Algebra.FiniteSeries.CoefficientLift

/-! # From one action to a lifted linear combination

Given the action of z, construct the one at u + vz by multiplication
and addition, then iterate it to realize the coefficient lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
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
open DividedPowers.OrdinaryRing DividedPowers.Euler

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_linear_action (p k D R S d a u v z g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (act : let q := pw p k
      let Y := translatedCoordinate p k D R S d a
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) z Y ≐ evalJet q D R S d (succ d) Y g) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    let Z := linearSpeed q D R S u v z
    let h := linearAction q D R S d a u v g
    Γ ⊢[PRAAx] jetRescale q D R S (succ d) Z Y ≐ evalJet q D R S d (succ d) Y h := by
  intro q Y Z h
  let L := coeffScalar q D R S
  let G := scalarAction q D R S d a
  have low := (translated_coordinate_initial p k D R S d a hp hq hD hR hd).andE₁
  have l := translated_scalar_action p k D R S d a u hp hq hD hR hd hu
  have r := translated_scalar_action p k D R S d a v hp hq hD hR hd hv
  exact translated_action_sum p k D R S d a (L u) (coeffMul q D R S (L v) z)
    (G u) (evalJet q D R S d (succ d) (G v) g) hp hq hD hR hd
    (.andI l (composed_scalar_action q D R S d a Y v z g hq hD hR low r act))

theorem translated_linear_lift (p k D R S d a u v z g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (act : let q := pw p k
      let Y := translatedCoordinate p k D R S d a
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) z Y ≐ evalJet q D R S d (succ d) Y g) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    let Z := linearSpeed q D R S u v z
    let h := linearAction q D R S d a u v g
    Γ ⊢[PRAAx] jetRescale q D R S (succ d) (coeffLift p k D R S Z) Y ≐
      evalJet q D R S d (succ d) Y (rescaleIteration q D R S d h (pw q k)) :=
  rescale_iteration _ _ _ _ _ _ _ _ _ hq hD hR hd
    (translated_coordinate_initial p k D R S d a hp hq hD hR hd).andE₁
    (translated_linear_action p k D R S d a u v z g hp hq hD hR hd hu hv act)

#print axioms translated_linear_action
#print axioms translated_linear_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
