import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianWindowShift
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalDyadicOrbit

/-! # A translated window of a dyadic rotation

The rational rotation need not have finite order. Its endpoint
discrepancy bounds the cost of translating one complete window. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianWindow

open_ipra

open private half_turn negative_one_unit negative_one_square from
  IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalDyadicOrbit

open GaussianBalancedRadiusSyntax (unit unit_positive)
open GaussianFiniteSumSquaredNorm (divideCount)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianRationalMetric (distanceBounded qnegative_canonical)
open GaussianRationalPowerAlgebra (power_add power_composition power_two unit_power unit_bounded
  qmul_commutative)
open GaussianRationalPowerDifference (unit_disk_power_difference)
open GaussianRationalReciprocal (power powerF power_canonical)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qone qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_turn (k t : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (power (rotation k t) (unit (succ k))) qone
      (unit (succ k)) (unit t) := by
  let z := rotation k t
  let m := unit k
  have near := unit_disk_power_difference (Γ := Γ) (power z m) minusOne m (unit t) two
    (unit_positive t) (unit_bounded _ (unit_power z m (rotation_unit k t)))
    (unit_bounded _ negative_one_unit) (half_turn k t)
  have size : Γ ⊢[PRAAx] unit (succ k) ≐ two*m := GaussianDyadicOrbitIndices.size k
  have e := (power_composition (Γ := Γ) z m two).eqTrans
    (congrAp2 powerF ((mul_comm m two).eqTrans size.eqSymm) (.eqRefl z))
  exact distance_congr e ((power_two minusOne (qnegative_canonical qone)).eqTrans negative_one_square)
    size.eqSymm (.eqRefl _) near

theorem turn_distance (k t a : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (power (rotation k t) (unit (succ k)+a))
      (power (rotation k t) a) (unit (succ k)) (unit t) := by
  have u := unit_bounded _ (unit_power (Γ := Γ) (rotation k t) a (rotation_unit k t))
  exact distance_congr (((power_add _ _ _).eqTrans (qmul_commutative _ _)).eqSymm)
    (qmul_one_right _ (power_canonical _ _)) (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound _ _ _ _ _ (unit_positive t) u (full_turn k t))

/-- One turn of an orbit of an observable F with a rational Lipschitz bound.
Only the endpoint comparisons for this particular shift are needed. -/
theorem dyadic_window_mean (f : PTm 2) (s k t x H : PTm n)
    (h : Γ ⊢[PRAAx] endpointPairs f s (unit (succ k)) x (unit (succ k)*H) (unit t)) :
    let m := unit (succ k)
    Γ ⊢[PRAAx] distanceBounded (divideCount m (window f s m x)) (divideCount m (sum f m x))
      (s*H) (unit t) := by
  intro m
  have hm := unit_positive (Γ := Γ) (succ k)
  have ht := unit_positive (Γ := Γ) t
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hm ht) ht
    (le_of_eq_add (d := zero) (by ipra_ring)) (window_mean_distance hm ht h)

#print axioms full_turn
#print axioms turn_distance
#print axioms dyadic_window_mean

end LeanProofs.IPRA.Analysis.GaussianWindow
