import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceBarrierPower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceExponentialRepresentative
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianNonnegativePowerDistance

/-! Independent cofinal comparison of the finite positive barrier and
twice the original rational logarithm's exponential. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrierAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_bounded radius_power)
open GaussianFastValueCut (exponent query_budget)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive_multiply)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qmul ofGaussian_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (budget power_distance_bound)
open GaussianRationalReciprocal (power)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrimeRemainderPositiveLaplaceBarrier (barrier)
open PrimeRemainderPositiveLaplaceBarrierName (sample)
open PrimeRemainderPositiveLaplaceBarrierPower (sample_power_against_target)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def doubledExponential (a b j w q : PTm n) : PTm n :=
  qmul (radiusPoint two one) (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q a b j w)

def radius (a b j w : PTm n) : PTm n :=
  GaussianNameBounds.U PrimeRemainderPositiveLaplaceExponentialRepresentative.nameF
    (PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b j w) +
  GaussianNameBounds.U PrimeRemainderPositiveLaplaceRationalExponential.nameF
    (PrimeRemainderPositiveLaplaceRationalExponential.data a b j w)

def exponentialCost (a b j w : PTm n) : PTm n := pw two w *
  (budget (radius a b j w) two w + PrimeRemainderPositiveLaplaceRationalExponential.powerCost a b j w)

theorem doubled_power_against_target (a b j w q : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] distanceBounded (power (doubledExponential a b j w q) w)
      (PrimeRemainderPositiveLaplaceBarrierPower.target a b j w) (exponentialCost a b j w) (unit q) := by
  let P := PrimeRemainderPositiveLaplaceExponentialRepresentative.nameF
  let E := PrimeRemainderPositiveLaplaceRationalExponential.nameF
  let x := PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b j w
  let y := PrimeRemainderPositiveLaplaceRationalExponential.data a b j w
  let u := ap2 P q x
  let v := ap2 E q y
  let S := GaussianNameBounds.U P x
  let T := GaussianNameBounds.U E y
  let R := radius a b j w
  let H := pw two w
  let C := budget R two w + PrimeRemainderPositiveLaplaceRationalExponential.powerCost a b j w
  let W := PrimeRemainderPositiveLaplaceRationalExponential.target a b j
  have uB : Γ ⊢[PRAAx] bounded u R one :=
    bounded_radius_mono_same (le_refl one) (le_add_right S T)
      (GaussianNameBounds.sample_bound P x q (PrimeRemainderPositiveLaplaceExponentialRepresentative.name_regular a b j w ha hb))
  have vB : Γ ⊢[PRAAx] bounded v R one :=
    bounded_radius_mono_same (le_refl one) (le_add_left T S)
      (GaussianNameBounds.sample_bound E y q (PrimeRemainderPositiveLaplaceRationalExponential.name_regular a b j w ha hb))
  have eq := PrimeRemainderPositiveLaplaceExponentialRepresentative.original_exponential a b j w ha hb hw
  have pD := unit_positive (Γ := Γ) q
  have near := GaussianNameEquivalence.cross_diagonal_at q eq
  have powNear := power_distance_bound u v R two (unit q) w pD uB vB near
  have powOrig := PrimeRemainderPositiveLaplaceRationalExponential.sample_power_error q a b j w ha hb hw
  have joined : Γ ⊢[PRAAx] distanceBounded (power u w) W C (unit q) :=
    distance_triangle_same _ _ _ _ _ _ pD powNear powOrig
  have scaled := distance_mul_left_one pD (radius_bounded H one (le_refl one)) joined
  have hA := pw_one_le ha j
  have l : Γ ⊢[PRAAx] qmul (radiusPoint H one) (power u w) ≐ power (doubledExponential a b j w q) w :=
    ((GaussianRationalSyntheticDivision.qmul_congr ((radius_power two one w (le_refl one)).eqTrans
      (radius_congr (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base w))).eqSymm (.eqRefl _)).eqTrans
      (GaussianRationalPowerAlgebra.power_product (radiusPoint two one) u w).eqSymm)
  have r : Γ ⊢[PRAAx] qmul (radiusPoint H one) W ≐ PrimeRemainderPositiveLaplaceBarrierPower.target a b j w :=
    (radius_multiply H one (pw b j) (pw a j) (le_refl one) hA).eqTrans
      (radius_congr (mul_comm _ _) (one_mul _))
  exact distance_congr l r (.eqRefl _) (.eqRefl _) scaled

def powerPrecision (k r : PTm n) : PTm n := r*succ k+one

def barrierClock (k r : PTm n) : PTm n :=
  exponent (PrimeRemainderPositiveLaplaceBarrierPower.powerCost k) (powerPrecision k r)

def exponentialClock (a b j k r : PTm n) : PTm n :=
  exponent (exponentialCost a b j (succ k)) (powerPrecision k r)

private theorem precision_read (k r : PTm n) :
    Γ ⊢[PRAAx] unit (powerPrecision k r) ≐ two*pw (unit r) (succ k) :=
  (pw_add two (r*succ k) one).eqTrans ((congrMul (pw_pow two r (succ k)).eqSymm (pw_one two)).eqTrans (mul_comm _ _))

private theorem all_later_paid (C request p : PTm n) (h : Γ ⊢[PRAAx] le (exponent C request) p) :
    Γ ⊢[PRAAx] le (C*unit request) (unit p) :=
  le_trans (query_budget C request) (GaussianExponentialReference.unit_monotone h)

/-- At independently late original barrier and exponential clocks,
the nonnegative samples agree at any requested dyadic precision. -/
theorem observations_agree (a b j k r p q : PTm n)
    (ha : Γ ⊢[PRAAx] le b a) (hb : Γ ⊢[PRAAx] le one b)
    (hp : Γ ⊢[PRAAx] le (barrierClock k r) p)
    (hq : Γ ⊢[PRAAx] le (exponentialClock a b j k r) q) :
    Γ ⊢[PRAAx] distanceBounded (sample p a b j (succ k))
      (doubledExponential a b j (succ k) q) one (unit r) := by
  let w := succ k
  let U := sample p a b j w
  let V := doubledExponential a b j w q
  let D := unit (powerPrecision k r)
  let B := pw (unit r) w
  let T := PrimeRemainderPositiveLaplaceBarrierPower.target a b j w
  have hD := unit_positive (Γ := Γ) (powerPrecision k r)
  have hB := pw_one_le (unit_positive (Γ := Γ) r) w
  have hW := Common.one_le_succ (Γ := Γ) k
  have raw := sample_power_against_target a b j k p ha hb
  have signed := doubled_power_against_target a b j w q (le_trans hb ha) hb hW
  have P : Γ ⊢[PRAAx] distanceBounded (power U w) T one D :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive p) hD
      (le_congr (.eqRefl _) (one_mul _).eqSymm
        (all_later_paid (PrimeRemainderPositiveLaplaceBarrierPower.powerCost k) (powerPrecision k r) p hp)) raw
  have Q : Γ ⊢[PRAAx] distanceBounded (power V w) T one D :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive q) hD
      (le_congr (.eqRefl _) (one_mul _).eqSymm
        (all_later_paid (exponentialCost a b j w) (powerPrecision k r) q hq)) signed
  have powerNear := distance_triangle_same _ _ _ _ _ _ hD P (distance_symmetric _ _ _ _ hD Q)
  have pay : Γ ⊢[PRAAx] le ((one+one)*B) (one*D) :=
    le_congr (by ipra_ring) ((precision_read k r).eqSymm.eqTrans (one_mul D).eqSymm) (le_refl (two*B))
  have bound := distance_radius_mono _ _ _ _ _ _ hD hB pay powerNear
  exact GaussianNonnegativePowerDistance.inverse_unit_power_distance U V w (unit r)
    (ofGaussian_canonical _ _ (unit_positive p)) (GaussianRationalHorner.qmul_canonical _ _)
    (actual_positive_fraction (barrier a b j w (unit p)) (unit p) (unit_positive p))
    (positive_multiply _ _ (actual_positive_fraction two one (le_refl one))
      (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample_positive q a b j w)) hW (unit_positive r) bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrierAgreement
