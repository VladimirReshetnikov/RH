import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianCountedDistance
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalDivisionByNatural

/-! # Recovering a mean after clearing the sample count

The normalization is multiplication by the Gaussian rational 1/N.
It cancels a positive count exactly on canonical values. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm

open_ipra

open ComplexLogarithmRemainder (oneCode)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalDivisionByNatural (inverse_bound)
open GaussianRationalHorner (qmul ofGaussian canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (qmul_unit_fraction)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N w y A D : PTm n}

def divideCount (N y : PTm n) := qmul (ofGaussian oneCode N) y

ipra_subst divideCount

theorem divide_times_count (hn : Γ ⊢[PRAAx] le one N) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] divideCount N (timesCount N w) ≐ w := by
  have inv := (qmul_commutative _ _).eqTrans (qmul_unit_fraction hn)
  exact (qmul_congr (.eqRefl _) (qmul_congr (count_point N) (.eqRefl w))).eqTrans
    (qmul_roundtrip _ _ w inv hw)

theorem mean_distance (hn : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] canonical w)
    (h : Γ ⊢[PRAAx] distanceBounded (timesCount N w) y (N*A) D) :
    Γ ⊢[PRAAx] distanceBounded w (divideCount N y) A D := by
  have e := distance_mul_left hn hd (inverse_bound N hn) h
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hn hd) hd
    (le_of_eq_add (d := zero) (by ipra_ring))
    (distance_congr (divide_times_count hn hw) (.eqRefl _) (.eqRefl _) (.eqRefl _) e)

#print axioms divide_times_count
#print axioms mean_distance

end LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm
