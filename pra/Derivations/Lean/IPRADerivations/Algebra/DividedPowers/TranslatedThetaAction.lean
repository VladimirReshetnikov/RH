import IPRADerivations.Algebra.DividedPowers.ThetaJetAction
import IPRADerivations.Algebra.DividedPowers.WeightedThetaCoordinates
import IPRADerivations.Algebra.DividedPowers.TranslatedCubic

/-! # A translated parameter action from a longer theta test

A normalized denominator and a unit speed suffice. The extra two rows
are used in the raw test, at the original modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open DividedPowers.TableRing DividedPowers.OrdinaryRing

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_theta_action (p k D R S d a z δ m P e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p k) D R S)
    (inv : let b : TableContext Γ := ⟨pw p k,D,R,S,succ d,hq,hD,hR⟩
           constantTable b w * constantTable b z = 1)
    (test : let C : TableContext Γ := ⟨pw p k,D,R,S,succ (succ d),hq,hD,hR⟩
            curveThetaTest C a (coeffZero (pw p k) D) z δ m P (constantTable C e)) :
    let q := pw p k
    let Y := translatedCoordinate p k D R S d a
    Γ ⊢[PRAAx] jetRescale q D R S (succ d) z Y ≐
      evalJet q D R S d (succ d) Y (thetaAction q D R S d a δ m P e w) := by
  intro q Y
  let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
  let H := curveHistory q D R S a (coeffZero q D) d
  let W := jetWeights derivativeFactor q D (succ d) (pairT p k)
  let x := W (sequence readX (succ d) H)
  let y := W (sequence readY (succ d) H)
  have hx : Γ ⊢[PRAAx] x ≐ translatedX p k D R S d a := derivative_map_X p k D d H
  have hy : Γ ⊢[PRAAx] y ≐ Y := derivative_map_Y p k D d H
  have low : Γ ⊢[PRAAx] jetVanish q D (succ d) y one := by
    ipra_rw [hy] using [subst_jetVanish]
    exact (translated_coordinate_initial p k D R S d a hp hq hD hR hd).andE₁
  have recover : Γ ⊢[PRAAx] x ≐ evalJet q D R S d (succ d) y (cubicIteration q D R S d a d) :=
    hx.eqTrans ((translated_x_polynomial p k D R S d a hp hq hD hR hd).eqTrans
      (eval_jet_congr _ _ _ _ _ _ hy.eqSymm (.eqRefl _)))
  have coords := weighted_theta_coordinates c derivativeFactor (pairT p k) a z δ m P e w
    (derivative_factor_initial p k hp hq) (derivative_product p k D R S (succ d) hp hD) inv test
  have action := theta_action_of_coordinates c a z δ m P e w x y hd (ModularArithmetic.odd_power p k odd)
    low recover hP coords
  exact (jet_rescale_congr _ _ _ _ _ (.eqRefl _) hy.eqSymm).eqTrans
    (action.eqTrans (eval_jet_congr _ _ _ _ _ _ hy (.eqRefl _)))

#print axioms translated_theta_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
