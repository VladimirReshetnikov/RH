import IPRADerivations.Algebra.FiniteSeries.CongruenceZeroTangent
import IPRADerivations.Algebra.FiniteSeries.CongruenceTangent
import IPRADerivations.Algebra.DividedPowers.ProjectedCoordinate
import IPRADerivations.Algebra.FiniteSeries.EvaluationFixed
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeightFactorial

/-! # Recover a horizontal coefficient before clearing

The first row of each class below I and the first positive row of
class zero satisfy the same factorial identity at the original modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.ExponentialScalar (weight_factorial)

variable [ModularCoefficients]

private theorem horizontal_factorial (p k D R S d a j B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (live : Γ ⊢[PRAAx] lt j (succ d))
    (first : Γ ⊢[PRAAx] entry (translatedX p k D R S d a) j ≐ coeffScale (pw p k) D (pw p j) B) :
    let q := pw p k
    let H := curveHistory q D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] coeffScale q D (pw p j) (coeffScale q D (fact j) B) ≐
      coeffScale q D (pw p j) (inst2 readX j H) := by
  let q := pw p k
  have pos := le_trans Common.one_le_two hq
  have raw := (sequence_decode readX (x := clearedCurve p k D R S a (coeffZero q D) d) live).eqTrans
    (readX_row (derivative_row_at _ _ _ _ _ _ (Common.le_of_lt_succ live)))
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  ipra_rw [mul_comm (pw p j) (fact j)] using [subst_coeffScale]
  refine (scale_mul _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (scalar_right_congr _ _ _ (first.eqSymm.eqTrans raw)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  exact coeff_scale_residue _ _ _ _ _ pos
    ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans (weight_factorial _ _ _ hp))

variable [MonicCoefficients] [CoordinateCoefficients]

theorem projected_x_factorial (p k D I R S d a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I) (live : Γ ⊢[PRAAx] lt I (succ d))
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let X := projectedX q D R S d a E
    let H := curveHistory q D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] coeffScale q D (pw p I) (coeffScale q D (fact I) (entry X I)) ≐
      coeffScale q D (pw p I) (inst2 readX I H) := by
  let q := pw p k
  let X := projectedX q D R S d a E
  have hd := le_trans hI (Common.le_of_lt_succ live)
  have init := curve_parameter_initial p k D I R S d a hp hq hD hR hd
  have proj := projected_x_part p k D I R S d a E zero hp hq hD hR hd hI he change
  have first := congruence_zero_tangent q D R S d I p _ _ X hq hD hR hI live
    init.andE₁ init.andE₂ (eval_jet_fixed _ _ _ _ _ _ _ _ hq hD hR) proj
  exact horizontal_factorial p k D R S d a I _ hp hq live first

theorem projected_x_factorial_below (p k D I R S d a E j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (gap : Γ ⊢[PRAAx] lt j I) (live : Γ ⊢[PRAAx] lt j (succ d))
    (he : Γ ⊢[PRAAx] jetVanish (pw p k) D (succ d) E two)
    (change : let q := pw p k
      Γ ⊢[PRAAx] curveParameter p k D I R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E)) :
    let q := pw p k
    let X := projectedX q D R S d a E
    let H := curveHistory q D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] coeffScale q D (pw p j) (coeffScale q D (fact j) (entry X j)) ≐
      coeffScale q D (pw p j) (inst2 readX j H) := by
  let q := pw p k
  let X := projectedX q D R S d a E
  have hI := lt_of_le_of_lt (zero_le _) gap
  have init := curve_parameter_initial p k D I R S d a hp hq hD hR hd
  have proj := projected_x_part p k D I R S d a E j hp hq hD hR hd hI he change
  have first := congruence_tangent q D R S d I j p _ _ X hq hD hR gap live
    init.andE₁ init.andE₂ (eval_jet_fixed _ _ _ _ _ _ _ _ hq hD hR) proj
  exact horizontal_factorial p k D R S d a j _ hp hq live first

#print axioms projected_x_factorial
#print axioms projected_x_factorial_below

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
