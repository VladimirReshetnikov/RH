import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerContourCorrected
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelBound

/-!
# The bound on the unit circle through the function of Newman's method

The pole is `c = centeredVertex J one zero one zero`, and `circlePoint J X w = c + w/X`.

* `circle_point_near`: for `|w| = 1` and `X ≥ 1` the point `c + w/X` is within `1/X` of the
  pole.
* `corrected_product_of_function`: let `z = c + w/X` with `|w| = 1`, where
  `X ≥ scheduledRadius (M^e) N + principalRadius M J`, and let `Q` be an arbitrary table with
  `|Q(w)| ≤ Bq` and `Bq·diskCap M e J N ≤ 2^(K+1)`. If

      |(newmanFunction(z) + (z - c)·Hd(z))·Q(w)| ≤ A,

  then the same product with the polynomial model `correctedModel … K Hd` in place of the
  function is at most `1 + A`. The step is `PrimeWindowTowerModelNewman.newman_model_error`.
* `tower_supply_of_sample_bound`: `towerSupply T` from a bound for `G(c + w/X)·Q(w)` at one
  computed sample point `w` of the unit circle, for an arbitrary table `G` with `G(c) = 1`.
* `tower_supply_of_function_bound`: `towerSupply T` from the bound of
  `corrected_product_of_function` for the function of Newman's method at one computed sample
  point, with the kernel table `kernelTable p l d Kq`.

The sample point is `entry S i` for the index `i = failingIndex P S m A 1` of
`PrimeWindowTowerContourMeanBound`; it is a canonical Gaussian rational of absolute value `1`
(`CountedDiskDyadicMean.sample_row_unit`), and the bound is required in the context extended by
`i < m`. A bound that is derivable at every canonical point of the unit circle, for arbitrary
terms in an arbitrary context, applies to it.

The module is conditional on the bound at the sample point (`bound`). It does not construct the
table `Hd` and proves no bound for the function or for the kernel on the circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourFunction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskDyadicMean (sampleCount sample_count_positive sample_row_unit samples)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric
  norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate qadd qadd_canonical qmul qmul_canonical qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative unit_bounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerContourCorrected (correctedDegree correctedModel corrected_at_pole
  corrected_evaluation corrected_length)
open PrimeWindowTowerContourMeanBound (circular_mean_bounded_at_index failingIndex)
open PrimeWindowTowerContourTable (productTable product_table_evaluation table_refutation)
open PrimeWindowTowerGuard (guardThreshold)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerKernel (kernelTable kernel_floor kernel_length)
open PrimeWindowTowerModelBound (diskCap)
open PrimeWindowTowerModelDefect (principalRadius scheduledRadius)
open PrimeWindowTowerModelNewman (newman_model_error)
open PrimeWindowTowerNewmanFunction (newmanFunction)
open PrimeWindowTowerRefutation (towerContext tower_supply_of_refutation)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The point `c + w/X` of the circle of radius `1/X` about the pole. -/
def circlePoint (J X w : PTm n) : PTm n :=
  qadd (centeredVertex J one zero one zero) (qmul (radiusPoint one X) w)

/-- For `|w| = 1` the point `c + w/X` is within `1/X` of the pole. -/
theorem circle_point_near (J X w : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] distanceBounded (circlePoint J X w) (centeredVertex J one zero one zero) one X := by
  let t := qmul (radiusPoint one X) w
  have step : Γ ⊢[PRAAx] bounded t one X :=
    bound_congr (.eqRefl _) (Common.mul_one_right one) (.eqRefl _)
      (bounded_product_one_right hX (radius_bounded one X hX) (unit_bounded w hu))
  exact bound_congr (qadd_sub_cancel _ t (qmul_canonical _ _)).eqSymm (.eqRefl _) (.eqRefl _)
    step

/-- **From the function to the model on the circle.** If
`|(newmanFunction(z) + (z - c)·Hd(z))·Q(w)| ≤ A` at `z = c + w/X`, `|w| = 1`, with
`|Q(w)| ≤ Bq` and `Bq·diskCap M e J N ≤ 2^(K+1)`, then
`|correctedModel(z)·Q(w)| ≤ 1 + A`. -/
theorem corrected_product_of_function (M A₀ e J k u N X K Hd Q w Bq A : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A₀))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A₀) N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J one) k)
    (hk0 : Γ ⊢[PRAAx] le (clock zero) k)
    (hX : Γ ⊢[PRAAx] le (scheduledRadius (pw M e) N+principalRadius M J) X)
    (hu : Γ ⊢[PRAAx] unitCircle w)
    (hQ : Γ ⊢[PRAAx] bounded (evaluate Q w) Bq one)
    (pay : Γ ⊢[PRAAx] le (Bq*diskCap M e J N) (unit (succ K)))
    (main : Γ ⊢[PRAAx] bounded
      (qmul
        (qadd (newmanFunction M e J k (reportStage M J u) (circlePoint J X w))
          (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
            (evaluate Hd (circlePoint J X w))))
        (evaluate Q w)) A one) :
    Γ ⊢[PRAAx] bounded
      (qmul (evaluate (correctedModel M e J k (reportStage M J u) K Hd) (circlePoint J X w))
        (evaluate Q w)) (one+A) one := by
  let z := circlePoint J X w
  let c := centeredVertex J one zero one zero
  let F := newmanFunction M e J k (reportStage M J u) z
  let h := qmul (qsub z c) (evaluate Hd z)
  let q := evaluate Q w
  let U := unit (succ K)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have hX1 : Γ ⊢[PRAAx] le one X :=
    le_trans Common.one_le_two
      (le_trans (le_add_left two _) (le_trans (le_add_left (principalRadius M J) _) hX))
  have err := newman_model_error M A₀ e J k u N X K z hM h4 he level hN hk hk0
    (qadd_canonical _ _) hX (circle_point_near J X w hX1 hu)
  have sym := distance_symmetric _ _ _ _ hU err
  have sum := sum_distance _ _ h h _ zero U hU sym (distance_refl_zero h U hU)
  have prod := distance_mul_left_one hU hQ sum
  have close := distance_radius_mono _ _ _ _ one one hU (le_refl one)
    (le_congr (by unfold diskCap; ipra_ring) (one_mul U).eqSymm pay) prod
  have base : Γ ⊢[PRAAx] bounded (qmul q (qadd F h)) A one :=
    bound_congr (qmul_commutative _ _) (.eqRefl _) (.eqRefl _) main
  exact bound_congr
    ((qmul_commutative q _).eqTrans
      (qmul_congr (corrected_evaluation M e J k (reportStage M J u) K Hd z).eqSymm (.eqRefl q)))
    (.eqRefl _) (.eqRefl _) (norm_from_distance_same (le_refl one) close base)

/-- **The tower statement from a bound at one computed sample point.** For a table `G` of length
`dg+1` with `G(c) = 1` and a kernel table `Q` of length `dq+1` with `|Q(0)| ≥ A + 2`, a bound
`|G(c + w/X)·Q(w)| ≤ A` at the computed sample point `w` gives `towerSupply T`. -/
theorem tower_supply_of_sample_bound (T : PTm 2) (G dg J X Q dq A : PTm 5)
    (hG : towerContext T ⊢[PRAAx] length G ≐ succ dg)
    (hQ : towerContext T ⊢[PRAAx] length Q ≐ succ dq)
    (pole : towerContext T ⊢[PRAAx] evaluate G (centeredVertex J one zero one zero) ≐ qone)
    (kernel : towerContext T ⊢[PRAAx] lower (evaluate Q qzero) (A+two) one)
    (bound :
      let P := productTable G dg J X Q dq
      let S := samples P (dg+dq) one
      let m := sampleCount (dg+dq)
      let i := failingIndex P S m A one
      (lt i m::towerContext T) ⊢[PRAAx]
        bounded (qmul (evaluate G (circlePoint J X (entry S i))) (evaluate Q (entry S i))) A
          one) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T := by
  let P := productTable G dg J X Q dq
  let S := samples P (dg+dq) one
  let m := sampleCount (dg+dq)
  let i := failingIndex P S m A one
  have row : (lt i m::towerContext T) ⊢[PRAAx] bounded (evaluate P (entry S i)) A one :=
    bound_congr (product_table_evaluation G dg J X Q dq (entry S i) hG.wk hQ.wk).eqSymm
      (.eqRefl _) (.eqRefl _) bound
  exact tower_supply_of_refutation T
    (table_refutation G dg J X Q dq one A hG hQ pole kernel
      (circular_mean_bounded_at_index P S m A one (sample_count_positive _) (le_refl one) row))

/-- **The tower statement from a bound for the function of Newman's method at one computed
sample point.** In the context `towerContext T` the base is `M = var 1` and the level exponent is
`e = var 3`. The terms `A₀`, `N` are the exponent and the inverse radius of the guards, `X` is
the inverse radius of the contour, `Hd` is an arbitrary table and the kernel is
`kernelTable p l d Kq`. -/
theorem tower_supply_of_function_bound (T : PTm 2)
    (A₀ J k u K N X Hd p l d Kq j A Bq : PTm 5)
    (hM : towerContext T ⊢[PRAAx] le two (var 1))
    (h4 : towerContext T ⊢[PRAAx] dvd (two*two) (var 1))
    (he : towerContext T ⊢[PRAAx] le two (var 3))
    (level : towerContext T ⊢[PRAAx] le (pw (var 1) (var 3)) (pw N A₀))
    (hN : towerContext T ⊢[PRAAx] le (guardThreshold (var 1) A₀) N)
    (hk : towerContext T ⊢[PRAAx] le (uniformStage (var 1) (var 3) J one) k)
    (hk0 : towerContext T ⊢[PRAAx] le (clock zero) k)
    (hX : towerContext T ⊢[PRAAx]
      le (scheduledRadius (pw (var 1) (var 3)) N+principalRadius (var 1) J) X)
    (hd : towerContext T ⊢[PRAAx] le one d)
    (hj : towerContext T ⊢[PRAAx] le j Kq)
    (large : towerContext T ⊢[PRAAx] le (((one+A)+two)*(fact j*pw d j)) (pw p j))
    (pay : towerContext T ⊢[PRAAx] le (Bq*diskCap (var 1) (var 3) J N) (unit (succ K)))
    (bound :
      let G := correctedModel (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
      let dg := correctedDegree (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
      let Q := kernelTable p l d Kq
      let P := productTable G dg J X Q (Kq*two)
      let S := samples P (dg+Kq*two) one
      let m := sampleCount (dg+Kq*two)
      let i := failingIndex P S m (one+A) one
      let w := entry S i
      (lt i m::towerContext T) ⊢[PRAAx]
        bounded
          (qmul
            (qadd
              (newmanFunction (var 1) (var 3) J k (reportStage (var 1) J u) (circlePoint J X w))
              (qmul (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
                (evaluate Hd (circlePoint J X w))))
            (evaluate Q w)) A one ⋏
          bounded (evaluate Q w) Bq one) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T := by
  let G := correctedModel (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
  let dg := correctedDegree (var 1) (var 3) J k (reportStage (var 1) J u) K Hd
  let Q := kernelTable p l d Kq
  let P := productTable G dg J X Q (Kq*two)
  let S := samples P (dg+Kq*two) one
  let m := sampleCount (dg+Kq*two)
  let i := failingIndex P S m (one+A) one
  let w := entry S i
  have hi : (lt i m::towerContext T) ⊢[PRAAx] lt i m := Prf.hyp0
  have unitW := (sample_row_unit P (dg+Kq*two) one i hi).andE₂
  exact tower_supply_of_sample_bound T G dg J X Q (Kq*two) (one+A)
    (corrected_length (var 1) (var 3) J k (reportStage (var 1) J u) K Hd)
    (kernel_length p l d Kq)
    (corrected_at_pole (var 1) (var 3) J k (reportStage (var 1) J u) K Hd)
    (kernel_floor p l d Kq j (one+A) hd hj large)
    (corrected_product_of_function (var 1) A₀ (var 3) J k u N X K Hd Q w Bq A hM.wk h4.wk
      he.wk level.wk hN.wk hk.wk hk0.wk hX.wk unitW bound.andE₂ pay.wk bound.andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourFunction
