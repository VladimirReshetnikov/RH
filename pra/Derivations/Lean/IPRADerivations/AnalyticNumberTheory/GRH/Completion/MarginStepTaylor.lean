import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryAffine
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartDerivativeTransport
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalFirstOrderPolynomial
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The second-order Taylor step of a coefficient table, from a cap on a disk

Let `C` be a coefficient table of length `d+1` (`d ≥ 1`), `x` a canonical Gaussian rational and
`D ≥ 1`. Suppose the cap

    `|C(x + w)| ≤ M`   for every `w` with `|w| ≤ 1/D`        (`centreCap C x 1 D M 1`).

Then for a step `h` with `|h| ≤ A/E` and `2·D·A ≤ E` (the step is at most half the radius of the
cap):

* `table_taylor_step`: `|C(x − h) − (C(x) − h·C'(x))| ≤ 8·D²·M·A²/E²`,
  where `C'` is the Horner derivative `GaussianRationalHornerDerivative.evaluate`. In the notation
  `|R| ≤ |h|²·M₂` the constant is `M₂ = 8·D²·M = 8·M/ρ²`, `ρ = 1/D` the radius of the cap. The
  degree `d` and the coefficients of `C` do not enter the bound.
* `table_slope`: `|C'(x)| ≤ D·M` (the Cauchy estimate on the same circle).
* `second_order_from_circle`: the same remainder between two canonical points `z`, `w`
  (`|w − z| ≤ A/E`), from a bound `M` of `C` on the circle of radius `1/D` about `z`
  (`PrimeRemainderCauchyScaledCircle.evaluatedCircle`):
  `|C(w) − C(z) − (w − z)·C'(z)| ≤ 8·D²·M·A²/E²`.
* `circle_of_centre_cap`: the circle bound from the cap.

The proof normalises the translated table to the unit circle (`dilated (translated C d z) d (1/D)`),
whose coefficients are bounded by `M` (the finite Cauchy estimates,
`normalized_coefficient_bounds`), and uses the divided difference of the normalised table
(`GaussianRationalContractiveDifference.divided_derivative_bound`) at the points `0` and
`D·(w − z)`, `|D·(w − z)| ≤ 1/2`.

Not proved here (explicit hypotheses): the length of the table, `d ≥ 1`, `x` canonical, the cap,
the bound of the step and `2·D·A ≤ E`. No cap of any table is produced in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepTaylor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalContractiveDifference (dividedValue divided_derivative_bound value_increment)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical evaluate qadd qmul qmul_canonical qzero)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative qsub_canonical)
open GaussianRationalPolynomialDilation (dilated dilation_evaluation)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left bounded_negative)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr qmul_zero_right)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr
  subst_translated)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qadd_zero_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle unitCircle subst_unitCircle
  normalized_coefficient_bounds)
open PrimeRemainderChartDerivativeTransport (translated_derivative)
open ChartDictionaryAffine (centreCap centre_cap_at subst_centreCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-- The Horner derivative at equal points. -/
theorem derivative_point_congr (C : PTm n) {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] deriv C u ≐ deriv C v :=
  congrAp3 GaussianRationalHornerDerivative.prefixF (.eqRefl (length C)) (.eqRefl C) h

/-- **The second-order remainder from a circle bound.**
`|C(w) − C(z) − (w − z)·C'(z)| ≤ 8·D²·M·A²/E²` if `|C| ≤ M` on the circle of radius `1/D` about
`z`, `|w − z| ≤ A/E` and `2·D·A ≤ E`. -/
theorem second_order_from_circle (C d z w D A E M : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hz : Γ ⊢[PRAAx] canonical z) (hw : Γ ⊢[PRAAx] canonical w)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hstep : Γ ⊢[PRAAx] distanceBounded w z A E)
    (hhalf : Γ ⊢[PRAAx] le (two*(D*A)) E)
    (hcirc : Γ ⊢[PRAAx] evaluatedCircle (translated C d z) (radiusPoint one D) M one) :
    Γ ⊢[PRAAx] bounded (qsub (qsub (evaluate C w) (evaluate C z)) (qmul (qsub w z) (deriv C z)))
      (num 8*(D*D*M)*(A*A)) (E*E) := by
  let T := translated C d z
  let r := radiusPoint one D
  let R := radiusPoint D one
  let F := dilated T d r
  let b := qmul R (qsub w z)
  let a : PTm n := qzero
  let V := dividedValue F a b
  let G := deriv F a
  have hT : Γ ⊢[PRAAx] length T ≐ succ d := translated_length C d z
  have hF : Γ ⊢[PRAAx] GaussianEuclideanResidualRadius.coefficientBounds F M :=
    normalized_coefficient_bounds T d r M hT hcirc
  have bCan : Γ ⊢[PRAAx] canonical b := qmul_canonical _ _
  have bx : Γ ⊢[PRAAx] bounded b (D*A) E :=
    bounded_product_one_left hE (radius_bounded D one (le_refl one)) hstep
  have half : Γ ⊢[PRAAx] bounded b one two :=
    bounded_radius_mono _ _ _ _ _ hE Common.one_le_two
      (le_congr (by ipra_ring) (one_mul E).eqSymm hhalf) bx
  have aBound : Γ ⊢[PRAAx] bounded a one two :=
    GaussianMonicResidualRadius.zero_bounded one two Common.one_le_two
  have diffB := qsub_zero_right b bCan
  have ab : Γ ⊢[PRAAx] distanceBounded b a (D*A) E :=
    bound_congr diffB.eqSymm (.eqRefl _) (.eqRefl _) bx
  have err : Γ ⊢[PRAAx] distanceBounded V G (M*succ one*succ one*(D*A)*succ one) E :=
    divided_derivative_bound F a b one M (D*A) E hF aBound half hE ab
  have inc : Γ ⊢[PRAAx] qsub (evaluate F b) (evaluate F a) ≐ qmul b V :=
    (value_increment F a b).eqTrans (qmul_congr diffB (.eqRefl _))
  have rem : Γ ⊢[PRAAx] qsub (qsub (evaluate F b) (evaluate F a)) (qmul b G) ≐ qmul b (qsub V G) :=
    (qsub_congr inc (.eqRefl _)).eqTrans
      (GaussianRationalRoundedPower.multiplication_difference b V G)
  have localRem : Γ ⊢[PRAAx] bounded (qsub (qsub (evaluate F b) (evaluate F a)) (qmul b G))
      (num 8*(D*D*M)*(A*A)) (E*E) :=
    bound_congr rem.eqSymm (by ipra_ring) (.eqRefl _)
      (bounded_product b (qsub V G) (D*A) E _ E hE hE bx err)
  have inverse : Γ ⊢[PRAAx] qmul r R ≐ GaussianRationalReciprocal.qone :=
    inverse_radius D one hD (le_refl one)
  have recover : Γ ⊢[PRAAx] qmul r b ≐ qsub w z :=
    GaussianRationalInvertibleNorm.qmul_roundtrip r R (qsub w z) inverse (qsub_canonical w z)
  have wRead : Γ ⊢[PRAAx] evaluate F b ≐ evaluate C w :=
    (dilation_evaluation T d r b hT).eqTrans
      ((translation_evaluation C d z (qmul r b) hC).eqTrans
        (evaluate_congr (.eqRefl C)
          ((qadd_congr (.eqRefl z) recover).eqTrans (add_sub_right z w hw))))
  have zRead : Γ ⊢[PRAAx] evaluate F a ≐ evaluate C z :=
    (dilation_evaluation T d r a hT).eqTrans
      ((translation_evaluation C d z (qmul r a) hC).eqTrans
        (evaluate_congr (.eqRefl C)
          ((qadd_congr (.eqRefl z) (qmul_zero_right r)).eqTrans (qadd_zero_right z hz))))
  -- the derivative of the normalised table at the origin is `C'(z)/D`
  have unscaled : Γ ⊢[PRAAx] qmul R (deriv F (qmul R (qzero : PTm n))) ≐ deriv T qzero :=
    GaussianRationalHornerDerivativeDilation.derivative_unscaled T d one D qzero hT (le_refl one) hD
  have gRead : Γ ⊢[PRAAx] qmul R G ≐ deriv C z :=
    (qmul_congr (.eqRefl R) (derivative_point_congr F (qmul_zero_right R).eqSymm)).eqTrans
      (unscaled.eqTrans ((translated_derivative C d z qzero hC hd).eqTrans
        (derivative_point_congr C (qadd_zero_right z hz))))
  have linRead : Γ ⊢[PRAAx] qmul b G ≐ qmul (qsub w z) (deriv C z) :=
    (qmul_congr (qmul_commutative R (qsub w z)) (.eqRefl G)).eqTrans
      ((qmul_associative (qsub w z) R G).eqTrans (qmul_congr (.eqRefl _) gRead))
  exact bound_congr (qsub_congr (qsub_congr wRead zRead) linRead) (.eqRefl _) (.eqRefl _) localRem

/-- The bound on the circle of radius `1/D` about `x`, from the cap on the disk. -/
theorem circle_of_centre_cap (C d x D M : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] centreCap C x one D M one) :
    Γ ⊢[PRAAx] evaluatedCircle (translated C d x) (radiusPoint one D) M one := by
  unfold evaluatedCircle
  ipra_enter [hw] with [hC, hD, cap] using [subst_length, subst_centreCap, subst_unitCircle,
    subst_radiusPoint, subst_translated]
  exact bound_congr (translation_evaluation _ _ _ _ hC).eqSymm (.eqRefl _) (.eqRefl _)
    (centre_cap_at _ _ _ _ _ _ _ cap
      (bound_congr (.eqRefl _) (one_mul one) (Common.mul_one_right _)
        (bounded_product _ (var 0) one _ one one hD (le_refl one) (radius_bounded one _ hD)
          (GaussianRationalPowerAlgebra.unit_bounded (var 0) hw))))

/-- **The slope from the cap**: `|C'(x)| ≤ D·M`. -/
theorem table_slope (C d x D M : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] centreCap C x one D M one) :
    Γ ⊢[PRAAx] bounded (deriv C x) (D*M) one :=
  PrimeWindowNearOneCauchy.derivative_bound C d x D M hd hD hC
    (circle_of_centre_cap C d x D M hC hD cap)

/-- **The Taylor step of a table.** `|C(x − h) − (C(x) − h·C'(x))| ≤ 8·D²·M·A²/E²` from the cap
`|C(x + w)| ≤ M` on `|w| ≤ 1/D`, for `|h| ≤ A/E`, `2·D·A ≤ E`. -/
theorem table_taylor_step (C d x h D A E M : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] canonical x) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hh : Γ ⊢[PRAAx] bounded h A E) (hhalf : Γ ⊢[PRAAx] le (two*(D*A)) E)
    (cap : Γ ⊢[PRAAx] centreCap C x one D M one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C (qsub x h))
      (qsub (evaluate C x) (qmul h (deriv C x))) (num 8*(D*D*M)*(A*A)) (E*E) := by
  have step : Γ ⊢[PRAAx] distanceBounded (qsub x h) x A E :=
    GaussianRationalFirstOrderPolynomial.increment_distance x (qnegative h) A E hE
      (bounded_negative h A E hE hh)
  have core := second_order_from_circle C d x (qsub x h) D A E M hC hd hx (qsub_canonical x h)
    hD hE step hhalf (circle_of_centre_cap C d x D M hC hD cap)
  refine bound_congr ?_ (.eqRefl _) (.eqRefl _) core
  ipra_gauss_eq

#print axioms second_order_from_circle
#print axioms table_slope
#print axioms table_taylor_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginStepTaylor
