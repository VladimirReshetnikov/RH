import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerContourReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerContourMeanBound

/-!
# The tower statement from a bound on the unit circle for an arbitrary table

`PrimeWindowTowerContourReduction` multiplies the model of the function of Newman's method by a
kernel table. Here the model is replaced by an arbitrary coefficient table `G` of length `dg+1`
with the value `1` at the pole `c = centeredVertex J one zero one zero`, and the bound for the
circle mean is replaced by a bound at the points of the unit circle. For an inverse radius `X`
and a kernel table `Q` of length `dq+1`,

    diskTable G dg J X            has the value  G(c + w/X)          at w,
    productTable G dg J X Q dq    has the value  G(c + w/X)·Q(w)     at w.

* `circleBound G J X Q A` is the object formula: for every canonical Gaussian rational `w` with
  `|w| = 1`, `|G(c + w/X)·Q(w)| ≤ A`.
* `mean_of_circle_bound`: `circleBound` bounds the mean of `productTable` over the computed
  rational points of the unit circle by `A`.
* `table_refutation`: if that mean is at most `A` in absolute value, `G(c) = 1` and
  `|Q(0)| ≥ A + 2`, the context is contradictory.
* `tower_supply_of_circle_bound`: in the context `towerContext T`, the hypotheses
  `G(c) = 1`, `|Q(0)| ≥ A + 2` and `circleBound G J X Q A` give `towerSupply T`.

The module is conditional on these hypotheses. It constructs neither `G` nor `Q` and proves no
bound on the circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ChangedLevelGridMesh (subst_centeredVertex)
open CountedDiskBlaschkeCircularMean (circularMean)
open CountedDiskDyadicMean (paid_mean sampleCount sample_count_positive sample_row_unit samples)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalClosedNormBall (closureDenominator)
open GaussianRationalDistanceOrder (distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate horner_canonical qadd qmul qzero subst_canonical
  subst_evaluate subst_qadd subst_qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalPolynomialProduct (product product_evaluation product_length)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open GaussianRationalTranslation (evaluate_congr translated translated_length
  translation_evaluation)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)
open PrimeRemainderCauchyScaledCircle (subst_unitCircle unitCircle)
open PrimeWindowSupplyTower (towerSupply)
open PrimeWindowTowerContourMeanBound (circular_mean_bounded_at_index failingIndex)
open PrimeWindowTowerContourReduction (bounded_lower_absurd)
open PrimeWindowTowerModelDefect (pole_canonical)
open PrimeWindowTowerRefutation (towerContext tower_supply_of_refutation)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## A table in the variable of the unit disk -/

/-- The table `G` in the variable `w` with `z = c + w/X`. -/
def diskTable (G dg J X : PTm n) : PTm n :=
  dilated (translated G dg (centeredVertex J one zero one zero)) dg (radiusPoint one X)

theorem disk_table_length (G dg J X : PTm n) :
    Γ ⊢[PRAAx] length (diskTable G dg J X) ≐ succ dg :=
  dilated_length _ _ _

theorem disk_table_evaluation (G dg J X w : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ dg) :
    Γ ⊢[PRAAx] evaluate (diskTable G dg J X) w ≐
      evaluate G (qadd (centeredVertex J one zero one zero) (qmul (radiusPoint one X) w)) :=
  (dilation_evaluation _ _ _ w (translated_length _ _ _)).eqTrans
    (translation_evaluation _ _ _ _ hG)

/-- The product of `G` in the variable of the unit disk and a kernel table `Q` of length
`dq+1`. -/
def productTable (G dg J X Q dq : PTm n) : PTm n := product (diskTable G dg J X) Q dg dq

theorem product_table_length (G dg J X Q dq : PTm n) :
    Γ ⊢[PRAAx] length (productTable G dg J X Q dq) ≐ succ (dg+dq) :=
  product_length _ _ _ _

/-- **The value of the product table.** At `w` it is `G(c + w/X)·Q(w)`. -/
theorem product_table_evaluation (G dg J X Q dq w : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ dg) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dq) :
    Γ ⊢[PRAAx] evaluate (productTable G dg J X Q dq) w ≐
      qmul (evaluate G (qadd (centeredVertex J one zero one zero) (qmul (radiusPoint one X) w)))
        (evaluate Q w) :=
  (product_evaluation _ _ _ _ w (disk_table_length G dg J X) hQ).eqTrans
    (qmul_congr (disk_table_evaluation G dg J X w hG) (.eqRefl _))

/-- **The value of the product table at the centre.** If `G(c) = 1` it is `Q(0)`. -/
theorem product_table_center (G dg J X Q dq : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ dg) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dq)
    (pole : Γ ⊢[PRAAx] evaluate G (centeredVertex J one zero one zero) ≐ qone) :
    Γ ⊢[PRAAx] evaluate (productTable G dg J X Q dq) qzero ≐ evaluate Q qzero :=
  (product_table_evaluation G dg J X Q dq qzero hG hQ).eqTrans
    ((qmul_congr
      ((evaluate_congr (.eqRefl _)
        ((qadd_congr (.eqRefl _) (qmul_zero_right _)).eqTrans
          (qadd_zero_right _ (pole_canonical J)))).eqTrans pole) (.eqRefl _)).eqTrans
      ((qmul_commutative qone _).eqTrans (qmul_one_right _ (horner_canonical _ _ _))))

/-! ## The bound on the unit circle -/

/-- For every canonical Gaussian rational `w` with `|w| = 1`: `|G(c + w/X)·Q(w)| ≤ A`. -/
def circleBound (G J X Q A : PTm n) : Fm PTm n :=
  .all (canonical (var 0) ⟶ unitCircle (var 0) ⟶
    bounded
      (qmul
        (evaluate (Syn.shift G)
          (qadd (centeredVertex (Syn.shift J) one zero one zero)
            (qmul (radiusPoint one (Syn.shift X)) (var 0))))
        (evaluate (Syn.shift Q) (var 0)))
      (Syn.shift A) one)

ipra_subst circleBound [Syn.subst_shift, Syn.shift_subst]

/-- The bound at one point of the unit circle. -/
theorem circle_bound_at (G J X Q A w : PTm n) (h : Γ ⊢[PRAAx] circleBound G J X Q A)
    (hw : Γ ⊢[PRAAx] canonical w) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] bounded
      (qmul (evaluate G (qadd (centeredVertex J one zero one zero) (qmul (radiusPoint one X) w)))
        (evaluate Q w)) A one := by
  have rule : Γ ⊢[PRAAx] canonical w ⟶ unitCircle w ⟶ bounded
      (qmul (evaluate G (qadd (centeredVertex J one zero one zero) (qmul (radiusPoint one X) w)))
        (evaluate Q w)) A one := by
    simpa [circleBound,Fm.subst_imp,subst_canonical,subst_unitCircle,subst_bounded,subst_qmul,
      subst_qadd,subst_evaluate,subst_centeredVertex,subst_radiusPoint,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h.allE w
  exact (rule.impE hw).impE hu

/-- **The mean from the bound on the circle.** -/
theorem mean_of_circle_bound (G dg J X Q dq Mc A : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ dg) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dq)
    (circle : Γ ⊢[PRAAx] circleBound G J X Q A) :
    Γ ⊢[PRAAx] bounded
      (circularMean (productTable G dg J X Q dq)
        (samples (productTable G dg J X Q dq) (dg+dq) Mc) (sampleCount (dg+dq))) A one := by
  let P := productTable G dg J X Q dq
  let S := samples P (dg+dq) Mc
  let m := sampleCount (dg+dq)
  let i := failingIndex P S m A one
  refine circular_mean_bounded_at_index P S m A one (sample_count_positive _) (le_refl one) ?_
  let Δ := lt i m::Γ
  have hi : Δ ⊢[PRAAx] lt i m := Prf.hyp0
  have unit := sample_row_unit P (dg+dq) Mc i hi
  have value := circle_bound_at G J X Q A (entry S i) circle.wk unit.andE₁ unit.andE₂
  exact bound_congr (product_table_evaluation G dg J X Q dq (entry S i) hG.wk hQ.wk).eqSymm
    (.eqRefl _) (.eqRefl _) value

/-! ## The reduction -/

/-- **The refutation from a circle mean.** If the mean of `productTable` over the computed
rational points of the unit circle has absolute value at most `A`, `G(c) = 1` and
`|Q(0)| ≥ A + 2`, the context is contradictory. -/
theorem table_refutation (G dg J X Q dq Mc A : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ dg) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dq)
    (pole : Γ ⊢[PRAAx] evaluate G (centeredVertex J one zero one zero) ≐ qone)
    (kernel : Γ ⊢[PRAAx] lower (evaluate Q qzero) (A+two) one)
    (contour : Γ ⊢[PRAAx] bounded
      (circularMean (productTable G dg J X Q dq)
        (samples (productTable G dg J X Q dq) (dg+dq) Mc) (sampleCount (dg+dq))) A one) :
    Γ ⊢[PRAAx] Fm.bot := by
  let P := productTable G dg J X Q dq
  have mean := paid_mean (Γ := Γ) P (dg+dq) Mc (product_table_length G dg J X Q dq)
  have hK : Γ ⊢[PRAAx] le one (closureDenominator (evaluate P qzero) Mc) := le_add_left _ _
  have near := distance_radius_mono_den (le_refl one) hK mean
  have value : Γ ⊢[PRAAx] bounded (evaluate P qzero) (one+A) one :=
    norm_from_distance_same (le_refl one) near contour
  exact bounded_lower_absurd (evaluate Q qzero) A
    (bound_congr (product_table_center G dg J X Q dq hG hQ pole) (add_comm one A) (.eqRefl _)
      value) kernel

/-- **The refutation from the bound on the circle.** -/
theorem circle_refutation (G dg J X Q dq A : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ dg) (hQ : Γ ⊢[PRAAx] length Q ≐ succ dq)
    (pole : Γ ⊢[PRAAx] evaluate G (centeredVertex J one zero one zero) ≐ qone)
    (kernel : Γ ⊢[PRAAx] lower (evaluate Q qzero) (A+two) one)
    (circle : Γ ⊢[PRAAx] circleBound G J X Q A) :
    Γ ⊢[PRAAx] Fm.bot :=
  table_refutation G dg J X Q dq one A hG hQ pole kernel
    (mean_of_circle_bound G dg J X Q dq one A hG hQ circle)

/-- **The tower statement from a bound on the unit circle.** If, for a table `G` of length
`dg+1`, a chart `J`, an inverse radius `X` and a kernel table `Q` of length `dq+1`, the context
`towerContext T` derives `G(c) = 1`, `|Q(0)| ≥ A + 2` and `|G(c + w/X)·Q(w)| ≤ A` for every
canonical Gaussian rational `w` with `|w| = 1`, then `towerSupply T` is derivable. -/
theorem tower_supply_of_circle_bound (T : PTm 2) (G dg J X Q dq A : PTm 5)
    (hG : towerContext T ⊢[PRAAx] length G ≐ succ dg)
    (hQ : towerContext T ⊢[PRAAx] length Q ≐ succ dq)
    (pole : towerContext T ⊢[PRAAx] evaluate G (centeredVertex J one zero one zero) ≐ qone)
    (kernel : towerContext T ⊢[PRAAx] lower (evaluate Q qzero) (A+two) one)
    (circle : towerContext T ⊢[PRAAx] circleBound G J X Q A) :
    ([] : List (Fm PTm 4)) ⊢[PRAAx] towerSupply T :=
  tower_supply_of_refutation T (circle_refutation G dg J X Q dq A hG hQ pole kernel circle)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerContourTable
