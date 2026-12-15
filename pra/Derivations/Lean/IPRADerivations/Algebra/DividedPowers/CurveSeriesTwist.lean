import IPRADerivations.Algebra.DividedPowers.TranslatedFactor
import IPRADerivations.Algebra.FiniteSeries.IntegralTwistFactor

/-! # Integral twist from the rescaled parameter and a theta certificate

Use the coefficient divisibility of the translated y-coordinate.
Its dilation witness passes through the cubic iteration and then
the theta polynomial. This proves the divisibility test on the full
twist quotient, with no inverse of the parameter scale. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open TableRing
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [UnitReduction]

theorem translated_factor_dilation (p k F R S X d a m P : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hd : Γ ⊢[PRAAx] le one d)
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a))) :
    let q := pw p k
    let D := jetRescale q F R S (succ d) X
    let x := D (translatedX p k F R S d a)
    let y := D (translatedCoordinate p k F R S d a)
    let y₀ := indexQuotient p F (succ d) y
    let x₀ := evalJet q F R S d (succ d) y₀ (cubicIteration q F R S d a d)
    let E t := evalJet q F R S m (succ d) t P
    Γ ⊢[PRAAx] jetDilation q F (succ d) p (E x₀) ≐ E x := by
  intro q D x y y₀ x₀ E
  refine (jet_dilation_eval _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact eval_jet_congr _ _ _ _ _ _
    (translated_x_dilation_witness p k F R S X d a hp hq hF hR hd div) (.eqRefl _)

theorem curve_series_integral_twist (p k F R S X d a h z j m P e u l g : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le d k)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S z (pred (pw p l)))
    (inv : Γ ⊢[PRAAx] rem (twistExponent p k d g * j) (pw (pw p k) (succ d)) ≐ one)
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p k) F R S)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p k) F one h ≐ h)
    (he : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pred q) e ≐ coeffScale q F two u)
    (balance : let q := pw p k
      Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F p u)
        (coeffMul q F R S (coeffPower q F R S z two) h) ≐ coeffScale q F j h)
    (test :
      let q := pw p k
      let c : TableContext Γ := ⟨q, F, R, S, d, hq, hF, hR⟩
      curveThetaTest c a (coeffZero q F) z j m P (ofTable c (jetConst q F d e))) :
    Γ ⊢[PRAAx] integralTwist p k F R S d l z g (curveSeries p k F R S X d a h) := by
  have act := curve_series_factor p k F R S X d a h z j m P e u hp hq hF hR hP norm he balance test
  have lift := translated_factor_dilation p k F R S X d a (succ (succ m)) P hp hq hF hR hd div
  have init := jet_rescale_initial _ _ _ _ d X _ hq hF hR
    (split_series_initial p k F R S d a h hp hq hF hR)
  have eq := twist_quotient_of_dilation p k F R S d z g (curveSeries p k F R S X d a h)
    j _ _ hq hF hR (jet_rescale_fixed _ _ _ _ _ _ _ hq hF hR) init inv act lift
  refine .andI gen ?_
  ipra_rw [eq] using [subst_indexDivisible]
  exact index_divisible_dilation _ _ _ _ _ hp hk

#print axioms translated_factor_dilation
#print axioms curve_series_integral_twist

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
