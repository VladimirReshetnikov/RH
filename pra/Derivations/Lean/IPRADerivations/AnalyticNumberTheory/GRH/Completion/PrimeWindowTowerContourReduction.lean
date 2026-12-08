import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelNewman
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerNewmanReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskDyadicMean
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneVariation

/-!
# The tower statement from a bound for a circle mean of the model times a kernel

Note. The mean bound assumed here is for the model alone. On the right half circle the kernel is
large and the model is of size one, so that bound cannot be obtained from pointwise bounds at the
sample points. The usable form subtracts the head of the class sum:
`PrimeWindowTowerContourCorrected.correctedModel` and
`PrimeWindowTowerContourNewman.tower_supply_of_newman_bound`.

The polynomial model `newmanModel M e J k k' K` of the function of Newman's method has the value
`1` at the pole `c`. For an inverse radius `X` and a kernel table `Q` of length `dq+1` in the
variable `w` of the unit disk,

    diskModel … X          has the value  newmanModel(c + w/X)                at w,
    contourTable … X Q dq  has the value  newmanModel(c + w/X) · Q(w)         at w,

and `contourTable` has the value `Q(0)` at `w = 0` (`contour_table_center`).

* `contour_refutation`: `CountedDiskDyadicMean.paid_mean` puts the value at `0` within `1` of the
  mean of the table over the computed rational points of the unit circle. If that mean has
  absolute value at most `A` and `|Q(0)| ≥ A + 2`, the context is contradictory.
* `tower_supply_of_contour_mean`: in the context `towerContext T` (the guards and an empty
  window), the two hypotheses

      kernel  : |Q(0)| ≥ A + 2,
      contour : |circle mean of contourTable| ≤ A

  give the fixed-base tower statement `towerSupply T`.

The module is conditional on `kernel` and `contour`. It constructs no kernel and proves no bound
for a circle mean. In Newman's method `Q` is the table of the kernel in the variable `w`, and
`contour` is the bound on the contour, which uses the empty window through the comparison of the
function of Newman's method with the class sum; `PrimeWindowTowerModelNewman.newman_model_error`
is the comparison of the model with that function at the points `c + w/X`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeCircularMean (circularMean)
open CountedDiskDyadicMean (paid_mean sampleCount samples)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalClosedNormBall (closureDenominator)
open GaussianRationalDistanceOrder (distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (evaluate horner_canonical positive_product qadd qmul qzero)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower lower_to_cleared)
open GaussianRationalMetric (bounded bounded_to_cleared)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalPolynomialProduct (product product_evaluation product_length)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open GaussianRationalTranslation (evaluate_congr translated translated_length
  translation_evaluation)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerModelCombine (joined pole_factor_length)
open PrimeWindowTowerModelDefect (pole_canonical)
open PrimeWindowTowerModelNewman (characterSumTable newmanModel newman_model_at_pole)
open PrimeWindowTowerModelQuotient (principalTable)
open PrimeWindowTowerRefutation (towerContext tower_supply_of_refutation)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## A bound against a floor -/

/-- `|v| ≤ A + 1` and `|v| ≥ A + 2` are contradictory. -/
theorem bounded_lower_absurd (v A : PTm n) (hb : Γ ⊢[PRAAx] bounded v (A+one) one)
    (hl : Γ ⊢[PRAAx] lower v (A+two) one) : Γ ⊢[PRAAx] Fm.bot := by
  let a := rawGaussian v
  let E := rawDen v
  have hE : Γ ⊢[PRAAx] le one E := raw_den_positive v
  have upper := bounded_to_cleared v a E (A+one) one hE (le_refl one) (raw_represents v) hb
  have floor := lower_to_cleared v a E (A+two) one hE (le_refl one) (raw_represents v) hl
  have squares : Γ ⊢[PRAAx] le (((A+two)*E)*((A+two)*E)) (((A+one)*E)*((A+one)*E)) :=
    le_congr (by ipra_ring) (by ipra_ring) (le_trans floor upper)
  have root : Γ ⊢[PRAAx] le ((A+two)*E) ((A+one)*E) := nat_sqrt_mono squares
  have strict : Γ ⊢[PRAAx] lt ((A+one)*E) ((A+two)*E) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left ((A+one)*E) hE)
  exact le_lt_absurd _ root strict

/-! ## The model in the variable of the unit disk -/

/-- The degree of the model. -/
def modelDegree (M e J k k' K : PTm n) : PTm n :=
  length (joined (characterSumTable (pw M e) J k K) (principalTable M J k' K))

theorem newman_model_length (M e J k k' K : PTm n) :
    Γ ⊢[PRAAx] length (newmanModel M e J k k' K) ≐ succ (modelDegree M e J k k' K) :=
  pole_factor_length _ _

/-- The model in the variable `w` with `z = c + w/X`. -/
def diskModel (M e J k k' K X : PTm n) : PTm n :=
  dilated
    (translated (newmanModel M e J k k' K) (modelDegree M e J k k' K)
      (centeredVertex J one zero one zero))
    (modelDegree M e J k k' K) (radiusPoint one X)

theorem disk_model_length (M e J k k' K X : PTm n) :
    Γ ⊢[PRAAx] length (diskModel M e J k k' K X) ≐ succ (modelDegree M e J k k' K) :=
  dilated_length _ _ _

/-- **The value of the model in the variable of the unit disk.** -/
theorem disk_model_evaluation (M e J k k' K X w : PTm n) :
    Γ ⊢[PRAAx] evaluate (diskModel M e J k k' K X) w ≐
      evaluate (newmanModel M e J k k' K)
        (qadd (centeredVertex J one zero one zero) (qmul (radiusPoint one X) w)) :=
  (dilation_evaluation _ _ _ w (translated_length _ _ _)).eqTrans
    (translation_evaluation _ _ _ _ (newman_model_length M e J k k' K))

/-- The model has the value `1` at the centre of the unit disk. -/
theorem disk_model_center (M e J k k' K X : PTm n) :
    Γ ⊢[PRAAx] evaluate (diskModel M e J k k' K X) qzero ≐ qone :=
  (disk_model_evaluation M e J k k' K X qzero).eqTrans
    ((evaluate_congr (.eqRefl _)
      ((qadd_congr (.eqRefl _) (qmul_zero_right _)).eqTrans
        (qadd_zero_right _ (pole_canonical J)))).eqTrans
      (newman_model_at_pole M e J k k' K))

/-- The product of the model in the variable of the unit disk and a kernel table `Q` of length
`dq+1`. -/
def contourTable (M e J k k' K X Q dq : PTm n) : PTm n :=
  product (diskModel M e J k k' K X) Q (modelDegree M e J k k' K) dq

theorem contour_table_length (M e J k k' K X Q dq : PTm n) :
    Γ ⊢[PRAAx] length (contourTable M e J k k' K X Q dq) ≐
      succ (modelDegree M e J k k' K+dq) :=
  product_length _ _ _ _

/-- **The value of the product table.** At `w` it is `newmanModel(c + w/X)·Q(w)`. -/
theorem contour_table_evaluation (M e J k k' K X Q dq w : PTm n)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ dq) :
    Γ ⊢[PRAAx] evaluate (contourTable M e J k k' K X Q dq) w ≐
      qmul
        (evaluate (newmanModel M e J k k' K)
          (qadd (centeredVertex J one zero one zero) (qmul (radiusPoint one X) w)))
        (evaluate Q w) :=
  (product_evaluation _ _ _ _ w (disk_model_length M e J k k' K X) hQ).eqTrans
    (qmul_congr (disk_model_evaluation M e J k k' K X w) (.eqRefl _))

/-- **The value of the product table at the centre.** It is `Q(0)`. -/
theorem contour_table_center (M e J k k' K X Q dq : PTm n)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ dq) :
    Γ ⊢[PRAAx] evaluate (contourTable M e J k k' K X Q dq) qzero ≐ evaluate Q qzero :=
  (product_evaluation _ _ _ _ qzero (disk_model_length M e J k k' K X) hQ).eqTrans
    ((qmul_congr (disk_model_center M e J k k' K X) (.eqRefl _)).eqTrans
      ((qmul_commutative qone _).eqTrans (qmul_one_right _ (horner_canonical _ _ _))))

/-! ## The reduction -/

/-- **The refutation from a circle mean.** If the mean of `contourTable` over the computed
rational points of the unit circle has absolute value at most `A`, and `|Q(0)| ≥ A + 2`, the
context is contradictory. -/
theorem contour_refutation (M e J k k' K X Q dq Mc A : PTm n)
    (hQ : Γ ⊢[PRAAx] length Q ≐ succ dq)
    (kernel : Γ ⊢[PRAAx] lower (evaluate Q qzero) (A+two) one)
    (contour : Γ ⊢[PRAAx] bounded
      (circularMean (contourTable M e J k k' K X Q dq)
        (samples (contourTable M e J k k' K X Q dq) (modelDegree M e J k k' K+dq) Mc)
        (sampleCount (modelDegree M e J k k' K+dq))) A one) :
    Γ ⊢[PRAAx] Fm.bot := by
  let P := contourTable M e J k k' K X Q dq
  let d := modelDegree M e J k k' K+dq
  have mean := paid_mean (Γ := Γ) P d Mc (contour_table_length M e J k k' K X Q dq)
  have hK : Γ ⊢[PRAAx] le one (closureDenominator (evaluate P qzero) Mc) := le_add_left _ _
  have near := distance_radius_mono_den (le_refl one) hK mean
  have value : Γ ⊢[PRAAx] bounded (evaluate P qzero) (one+A) one :=
    norm_from_distance_same (le_refl one) near contour
  exact bounded_lower_absurd (evaluate Q qzero) A
    (bound_congr (contour_table_center M e J k k' K X Q dq hQ) (add_comm one A) (.eqRefl _) value)
    kernel

/-- **The tower statement from a bound for the circle mean.** In the context `towerContext T` the
base is `var 1` and the level exponent is `var 3`. If, for some chart `J`, stages `k`, `k'`, cap
`K`, inverse radius `X` and kernel table `Q` of length `dq+1`, that context derives
`|Q(0)| ≥ A + 2` and that the mean of `newmanModel(c + w/X)·Q(w)` over the computed rational
points `w` of the unit circle has absolute value at most `A`, then `towerSupply T` is
derivable. -/
theorem tower_supply_of_contour_mean (T : PTm 2) (J k k' K X Q dq Mc A : PTm 5)
    (hQ : towerContext T ⊢[PRAAx] length Q ≐ succ dq)
    (kernel : towerContext T ⊢[PRAAx] lower (evaluate Q qzero) (A+two) one)
    (contour : towerContext T ⊢[PRAAx] bounded
      (circularMean (contourTable (var 1) (var 3) J k k' K X Q dq)
        (samples (contourTable (var 1) (var 3) J k k' K X Q dq)
          (modelDegree (var 1) (var 3) J k k' K+dq) Mc)
        (sampleCount (modelDegree (var 1) (var 3) J k k' K+dq))) A one) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T :=
  tower_supply_of_refutation T
    (contour_refutation (var 1) (var 3) J k k' K X Q dq Mc A hQ kernel contour)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourReduction
