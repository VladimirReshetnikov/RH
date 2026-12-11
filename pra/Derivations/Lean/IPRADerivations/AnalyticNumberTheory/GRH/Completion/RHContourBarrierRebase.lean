import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinFactor

/-! The barrier power can be multiplied into the spectral exponent
at three independent observation clocks. The left half-plane bound
removes the node-dependent magnitude from the precision budget. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourBarrierRebase

open_ipra
open LeanProofs.IPRA.Analysis
open ClosedFormsPowerNames (RepF mellin_barrier_product representative_power representative_regular)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianEuclideanDistanceName (fraction)
open GaussianEulerIntegrandName (coefficient powerF powerData)
open GaussianEulerPowerIncrement (point)
open GaussianExponentialReference (recode_fixed unit_monotone)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiply_at multiplyModulus)
open GaussianNameEquivalence (cross_diagonal_at cross_data_congr point_at)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors norm_from_distance_same
  distance_radius_mono distance_radius_mono_den)
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticBounds (natCode)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open RHContourMellinFactor (bounded_power exponent_read residual_left)
open RationalArgmin (rationalLE rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem barrier_bound (p a b j w : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] bounded (sample p a b j w) (num 4) one := by
  let u := qnegative (radiusPoint j w)
  let z := shifted (rawGaussian u) (rawDen u)
  let B := rawDen u
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b := .andI (le_trans hb ha) hb
  have low : Γ ⊢[PRAAx] rationalLE (fraction zero one) (fstT (radiusPoint j w)) :=
    GaussianRationalMetric.comparison_of_cleared _ _ zero j one w (le_refl _) hw
      (GaussianEuclideanDistanceName.fraction_represents _ _ (le_refl _))
      (GaussianPositiveExponentialOrder.radius_real_representation _ _ hw) (by ipra_le!)
  have e := exponent_read (Γ := Γ) u (qnegative_canonical _)
  have eu : Γ ⊢[PRAAx] qsub (radiusPoint zero one) (radiusPoint j w) ≐ u := by
    ipra_gauss_eq using [u,radiusPoint,radiusNumerator]
  have hu := rationalLE_congr (congrFst (eu.eqTrans e.eqSymm)) (.eqRefl _)
    (residual_left _ _ _ (le_refl _) low)
  have hp := bounded_power p z B a b (raw_den_positive _) hb ha hu
  have read : Γ ⊢[PRAAx] ClosedFormsPowerNames.powerData u a b ≐ powerData z B a b := by
    rw [ClosedFormsPowerNames.power_data_eq]
    exact (show Γ ⊢[PRAAx] ClosedFormsPowerNames.powerData (coefficient z B) a b ≐
      ClosedFormsPowerNames.powerData u a b by ipra_rw [e]).eqSymm
  have near := cross_diagonal_at p (cross_data_congr _ _ _ _ _ _ (.eqRefl _) read
    (representative_power a b j w hs hw))
  have h := distance_radius_mono _ _ _ _ two one (unit_positive p) (le_refl _)
    (by ipra_le! with [unit_positive (Γ := Γ) p]) near
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same (le_refl _) h hp)

theorem rebase (p t k m z B z' B' a b j w : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (hw : Γ ⊢[PRAAx] le one w) (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le m p) (ht : Γ ⊢[PRAAx] le m t) (hk : Γ ⊢[PRAAx] le m k)
    (left : Γ ⊢[PRAAx] rationalLE (fstT (coefficient (shifted z B) B)) (natCode zero))
    (eq : Γ ⊢[PRAAx] coefficient z' B' ≐
      qadd (coefficient (shifted z B) B) (qnegative (radiusPoint j w))) :
    Γ ⊢[PRAAx] distanceBounded (qmul (point p (shifted z B) B a b) (sample t a b j w))
      (point k z' B' a b) (num 14) (unit m) := by
  let x := powerData (shifted z B) B a b
  let y := PrimeRemainderPositiveLaplaceExponentialRepresentative.data a b j w
  let r := GaussianFastValueCut.exponent (multiplyModulus powerF RepF x y) k
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b := .andI (le_trans hb ha) hb
  have hr : Γ ⊢[PRAAx] le m r := le_trans hk (le_add_right _ _)
  have hu := unit_positive (Γ := Γ) m
  have hv := unit_positive (Γ := Γ) r
  have hx := GaussianEulerIntegrandName.power_regular (shifted z B) B a b (.andI hB hs)
  have xnear := distance_two_errors _ _ _ _ _ (unit_positive p) hv hu (unit_monotone hp)
    (unit_monotone hr) (point_at powerF x p r hx)
  have ynear := distance_two_errors _ _ _ _ _ (unit_positive t) hv hu (unit_monotone ht)
    (unit_monotone hr) (point_at RepF y t r (representative_regular a b j w hs))
  have first := distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hu (barrier_bound t a b j w hb ha hw) xnear)
  have second := distance_mul_left_one hu (bounded_power r (shifted z B) B a b hB hb ha left) ynear
  have linked := cross_diagonal_at k (mellin_barrier_product z B z' B' a b j w hs hw eq)
  have read := (multiply_at (Γ := Γ) powerF RepF x y k).eqTrans
    (recode_fixed _ (qmul_canonical _ _))
  have last := distance_radius_mono_den hu (unit_monotone hk)
    (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) linked)
  ipra_metric_chain [first,second,last]

#print axioms barrier_bound
#print axioms rebase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourBarrierRebase
