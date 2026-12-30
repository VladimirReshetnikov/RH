import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianDyadicCircularMean
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCauchyCoefficientPrecision
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianCountedDistance

/-! # A common dyadic orbit for unnormalized polynomial sums

The number and precision of the sample points can be fixed before
choosing the polynomial. The resulting bound on the total error
depends on its degree and an upper bound for its coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1970000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CountedDiskBlaschkeCircularMean (circularMean evaluationBody)
open CountedDiskCircularMeanError (center_distance)
open CountedDiskCircularPowerExpansion (weightedBody weightedData weighted_at subst_weightedData)
open CountedDiskRationalOrbitRows (orbitRows subst_orbitRows orbit_row_sum)
open GaussianBalancedRadiusSyntax (unit unit_positive subst_unit)
open GaussianCauchyCoefficientPrecision (coefficient_norm)
open GaussianFiniteSumSquaredNorm (timesCount count_point count_distance)
open GaussianInitialCoefficientBound (initialBound subst_initialBound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalDyadicOrbit (rotation subst_rotation degree_sum)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded subst_bounded distanceBounded)
open GaussianRationalNaturalScale (qmul_unit_fraction)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianUniformFiniteSumBound (summandsBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def circleRows (k t : PTm n) := orbitRows (rotation k t) (unit (succ k))

def orbitWeight (C d k : PTm n) :=
  initialBound C (succ d) * (num 8*unit k*unit k*unit k)

def orbitLoss (C d k : PTm n) := d * orbitWeight C d k

ipra_subst circleRows [subst_orbitRows,subst_rotation,subst_unit,PTm.subst_succ]
ipra_subst orbitWeight [subst_initialBound,PTm.subst_succ,PTm.subst_mul,PTm.subst_num,subst_unit]
ipra_subst orbitLoss [PTm.subst_mul,subst_orbitWeight]

theorem orbit_weight_bound (C d k t j : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] lt j (unit (succ k)))
    (hf : Γ ⊢[PRAAx] le (num 4*unit k*unit k) (unit t)) :
    Γ ⊢[PRAAx] bounded (inst2 weightedBody j (weightedData C d (circleRows k t) (unit (succ k))))
      (orbitWeight C d k) (unit t) := by
  have moment := bound_congr (orbit_row_sum (rotation k t) (unit (succ k)) j).eqSymm
    (.eqRefl _) (.eqRefl _) (degree_sum k t j hj hd hf)
  exact bound_congr (weighted_at C d (circleRows k t) (unit (succ k)) j).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left (unit_positive t) (coefficient_norm C d j) moment)

theorem clear_mean {C S m w E D : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded w (circularMean C S m) E (m*D)) :
    Γ ⊢[PRAAx] distanceBounded (timesCount m w) (sum evaluationBody m (pairT C S)) E D := by
  have eq : Γ ⊢[PRAAx] timesCount m (circularMean C S m) ≐ sum evaluationBody m (pairT C S) :=
    (qmul_congr (count_point m) (.eqRefl (circularMean C S m))).eqTrans
      (qmul_roundtrip _ _ _ (qmul_unit_fraction hm) (sum_canonical evaluationBody m (pairT C S)))
  have pos := Common.one_le_mul _ _ hm hd
  exact distance_radius_mono _ _ _ _ _ _ pos hd (le_of_eq_add (d := zero) (by ipra_ring))
    (distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _) (count_distance m pos h))

theorem dyadic_total (C d k t : PTm n) (hlen : Γ ⊢[PRAAx] length C ≐ succ d)
    (hd : Γ ⊢[PRAAx] lt d (unit (succ k)))
    (hf : Γ ⊢[PRAAx] le (num 4*unit k*unit k) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (timesCount (unit (succ k)) (evaluate C qzero))
      (sum evaluationBody (unit (succ k)) (pairT C (circleRows k t))) (orbitLoss C d k) (unit t) := by
  have hm := unit_positive (Γ := Γ) (succ k)
  have ht := unit_positive (Γ := Γ) t
  refine clear_mean hm ht (center_distance C d _ _ (orbitWeight C d k) _ hlen hm ht ?_)
  unfold summandsBounded
  ipra_enter [hi] with [hd,hf] using [subst_bounded,subst_weightedData,subst_circleRows,
    subst_orbitWeight,subst_unit,PTm.subst_succ,PTm.subst_num,PTm.subst_mul,inst2_shiftBody]
  exact orbit_weight_bound _ _ _ _ (succ (var 0)) (Common.one_le_succ _) (lt_of_le_of_lt hi hd) hf

#print axioms orbit_weight_bound
#print axioms clear_mean
#print axioms dyadic_total

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
