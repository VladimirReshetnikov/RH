import IPRADerivations.Algebra.DividedPowers.ProjectedLogLeading
import IPRADerivations.Algebra.DividedPowers.HorizontalFactorial
import IPRADerivations.Algebra.DividedPowers.FilteredLogProjection
import IPRADerivations.Algebra.FiniteSeries.FactorialResidueSign

/-! # Recover the inert logarithmic coefficient from the original curve

Below the period, the leading horizontal term is determined by the
tangent alone. Cancelling p^(p−1) and applying Wilson's congruence
identifies the logarithmic coefficient with the original derivative.
The comparison holds for every retained coordinate. -/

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
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree inert_width)

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem projected_log_history (p d D J R S U a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (hJ : Γ ⊢[PRAAx] le J D) (live : Γ ⊢[PRAAx] lt (pred p) (succ d))
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (inertDegree p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p (d+d)
    let H := curveHistory q D R S a (coeffZero q D) d
    Γ ⊢[PRAAx] coeffScale p J one (projectedLogCoefficient p d D R S U a E) ≐
      coeffScale p J one (inst2 readX (pred p) H) := by
  let I := inertDegree p
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hI := le_trans Common.one_le_two (inert_degree p hp.andE₁)
  have gap := lt_of_lt_of_le (Common.pred_lt (Common.pos_of_two_le hp.andE₁))
    (le_trans (le_add_right p one) (inert_width p hp))
  have room : Γ ⊢[PRAAx] lt (pred p) (d+d) := le_trans live
    (le_congr (succ_eq_add_one d).eqSymm (.eqRefl _) (Common.add_le_add (le_refl d) hd))
  have raw := projected_x_factorial_below p (d+d) D I R S d a E (pred p)
    hp hq hD hR hd gap live he change
  exact (projected_log_leading_at p (d+d) D I J R S U d a E hp hk hD hR hI hJ hd he gap live).eqTrans
    (factorial_residue_sign p (d+d) D J (pred p) _ _ hp room hJ (.eqRefl _) raw)

#print axioms projected_log_history

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
