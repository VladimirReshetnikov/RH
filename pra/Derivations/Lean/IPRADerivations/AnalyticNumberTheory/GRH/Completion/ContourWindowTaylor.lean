import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermCauchy
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The first-order Taylor remainder of a table from a cap on a larger disk

Let `C` be a coefficient table of length `d+1` (descending coefficients) and `z` a canonical point.
`tangent C d z u v` is a fixed Gaussian rational computed from `C`, `z` and the radius `u/v` (it is
the derivative at `0` of the table translated to `z` and dilated by `u/v`, multiplied by `v/u`;
its identification with `C'(z)` is not needed and not proved). With `S = tangent C d z u v`:

* `second_order_from_circle`: if `|C(z + (u/v)·ω)| ≤ M` for every `ω` of the unit circle
  (`evaluatedCircle (translated C d z) (radiusPoint u v) M one`), then for every canonical `w` with
  `|w - z| ≤ A/E` and `2·v·A ≤ u·E` (the step is at most half the radius),

      |C(w) - C(z) - (w - z)·S| ≤ 8·M·(v·A)² / (u·E)².

  The increment is `(w - z)` times the divided difference of the normalised table
  (`GaussianRationalContractiveDifference.value_increment`), and the divided difference is within
  `8·M·|w - z|·v/u` of the derivative at the centre (`divided_derivative_bound`), the coefficients of
  the normalised table being at most `M` by the finite Cauchy estimates
  (`PrimeRemainderCauchyScaledCircle.normalized_coefficient_bounds`).
* `circle_cap`: a cap `|P| ≤ M` on the disk `|w| ≤ 2L` gives the circle hypothesis with radius `L`
  at every centre `|z| ≤ L`.
* `disk_second_order`: under that cap, for `|z| ≤ L`, canonical `z`, `w`, `|w - z| ≤ A/E` and
  `2·A ≤ L·E`,

      |P(w) - P(z) - (w - z)·tangent P d z L 1| ≤ 8·M·A² / (L·E)².

Not proved here: nothing beyond the displayed hypotheses (the length of the table, `L ≥ 1`,
`u, v, E ≥ 1`, the cap, the positions of `z` and `w`, canonicity of `z` and `w`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowTaylor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalContractiveDifference (dividedValue divided_derivative_bound value_increment)
open GaussianRationalHorner (canonical evaluate positive_product qadd qmul qmul_canonical qzero)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalPolynomialDilation (dilated dilation_evaluation)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_sum)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qmul_zero_right)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr
  subst_translated)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qadd_zero_right)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle unitCircle subst_unitCircle
  normalized_coefficient_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The linear coefficient of the first-order expansion of `C` at `z`, read from the table
translated to `z` and dilated by `u/v`. -/
def tangent (C d z u v : PTm n) : PTm n :=
  qmul (radiusPoint v u)
    (GaussianRationalHornerDerivative.evaluate (dilated (translated C d z) d (radiusPoint u v)) qzero)

theorem tangent_identity (R h V G : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul (qmul R h) V) (qmul h (qmul R G)) ≐ qmul (qmul R h) (qsub V G) := by
  ipra_gauss_eq

/-- **The first-order remainder from a circle.** -/
theorem second_order_from_circle (C d z w u v A E M : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hz : Γ ⊢[PRAAx] canonical z) (hw : Γ ⊢[PRAAx] canonical w)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hE : Γ ⊢[PRAAx] le one E)
    (hstep : Γ ⊢[PRAAx] distanceBounded w z A E)
    (hhalf : Γ ⊢[PRAAx] le (two*(v*A)) (u*E))
    (hcirc : Γ ⊢[PRAAx] evaluatedCircle (translated C d z) (radiusPoint u v) M one) :
    Γ ⊢[PRAAx] bounded (qsub (qsub (evaluate C w) (evaluate C z)) (qmul (qsub w z) (tangent C d z u v)))
      (num 8*M*(v*A)*(v*A)) ((u*E)*(u*E)) := by
  let T := translated C d z
  let r := radiusPoint u v
  let R := radiusPoint v u
  let F := dilated T d r
  let b := qmul R (qsub w z)
  let a : PTm n := qzero
  let V := dividedValue F a b
  let G := GaussianRationalHornerDerivative.evaluate F a
  have hT : Γ ⊢[PRAAx] length T ≐ succ d := translated_length C d z
  have hF : Γ ⊢[PRAAx] GaussianEuclideanResidualRadius.coefficientBounds F M :=
    normalized_coefficient_bounds T d r M hT hcirc
  have bCan : Γ ⊢[PRAAx] canonical b := qmul_canonical _ _
  have hD : Γ ⊢[PRAAx] le one (u*E) := positive_product _ _ hu hE
  have bx : Γ ⊢[PRAAx] bounded b (v*A) (u*E) :=
    bounded_product R (qsub w z) v u A E hu hE (radius_bounded v u hu) hstep
  have half : Γ ⊢[PRAAx] bounded b one two :=
    bounded_radius_mono _ _ _ _ _ hD Common.one_le_two
      (le_congr (by ipra_ring) (one_mul _).eqSymm hhalf) bx
  have aBound : Γ ⊢[PRAAx] bounded a one two := zero_bounded one two Common.one_le_two
  have diffB := qsub_zero_right b bCan
  have ab : Γ ⊢[PRAAx] distanceBounded b a (v*A) (u*E) :=
    bound_congr diffB.eqSymm (.eqRefl _) (.eqRefl _) bx
  have err := divided_derivative_bound F a b one M (v*A) (u*E) hF aBound half hD ab
  have inc : Γ ⊢[PRAAx] qsub (evaluate F b) (evaluate F a) ≐ qmul b V :=
    (value_increment F a b).eqTrans (qmul_congr diffB (.eqRefl _))
  have prod := bounded_product b (qsub V G) (v*A) (u*E) _ (u*E) hD hD bx err
  have inverse : Γ ⊢[PRAAx] qmul r R ≐ GaussianRationalReciprocal.qone := inverse_radius v u hv hu
  have recover : Γ ⊢[PRAAx] qmul r b ≐ qsub w z :=
    qmul_roundtrip r R (qsub w z) inverse (qsub_canonical w z)
  have wRead : Γ ⊢[PRAAx] evaluate F b ≐ evaluate C w :=
    (dilation_evaluation T d r b hT).eqTrans
      ((translation_evaluation C d z (qmul r b) hC).eqTrans
        (evaluate_congr (.eqRefl C) ((qadd_congr (.eqRefl z) recover).eqTrans (add_sub_right z w hw))))
  have zRead : Γ ⊢[PRAAx] evaluate F a ≐ evaluate C z :=
    (dilation_evaluation T d r a hT).eqTrans
      ((translation_evaluation C d z (qmul r a) hC).eqTrans
        (evaluate_congr (.eqRefl C)
          ((qadd_congr (.eqRefl z) (qmul_zero_right r)).eqTrans (qadd_zero_right z hz))))
  have key : Γ ⊢[PRAAx] qmul b (qsub V G) ≐
      qsub (qsub (evaluate F b) (evaluate F a)) (qmul (qsub w z) (tangent C d z u v)) :=
    (tangent_identity R (qsub w z) V G).eqSymm.eqTrans (qsub_congr inc.eqSymm (.eqRefl _))
  exact bound_congr (key.eqTrans (qsub_congr (qsub_congr wRead zRead) (.eqRefl _)))
    (by ipra_ring) (.eqRefl _) prod

/-! ## The circle of radius `L` about a point of the disk `|z| ≤ L` -/

theorem circle_point (P d L M z w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (hz : Γ ⊢[PRAAx] bounded z L one) (hw : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] bounded (evaluate (translated P d z) (qmul (radiusPoint L one) w)) M one := by
  let t := qmul (radiusPoint L one) w
  have ht : Γ ⊢[PRAAx] bounded t (L*one) (one*one) :=
    bounded_product _ _ L one one one (le_refl one) (le_refl one) (radius_bounded L one (le_refl one))
      (GaussianRationalPowerAlgebra.unit_bounded w hw)
  refine bound_congr (translation_evaluation P d z t hP).eqSymm (.eqRefl _) (.eqRefl _)
    (disk_cap_at _ _ _ _ _ _ cap ?_)
  refine bounded_radius_mono _ _ _ _ _ ?_ (le_refl one) ?_
    (bounded_sum z t L one (L*one) (one*one) (le_refl one) ?_ hz ht)
  · ipra_pos
  · ipra_le!
  · ipra_pos

theorem circle_cap (P d L M z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (hz : Γ ⊢[PRAAx] bounded z L one) :
    Γ ⊢[PRAAx] evaluatedCircle (translated P d z) (radiusPoint L one) M one := by
  unfold evaluatedCircle
  ipra_enter [hw] with [hP,cap,hz] using [subst_length,subst_diskCap,subst_unitCircle,
    subst_radiusPoint,subst_translated]
  exact circle_point _ _ _ _ _ (var 0) hP cap hz hw

/-- **The first-order remainder on the disk.** A cap `|P| ≤ M` on `|w| ≤ 2L`, a centre `|z| ≤ L`
and a step `|w - z| ≤ A/E ≤ L/2` give `|P(w) - P(z) - (w - z)·S| ≤ 8·M·A²/(L·E)²`. -/
theorem disk_second_order (P d L M z w A E : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d)
    (hL : Γ ⊢[PRAAx] le one L) (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one)
    (hz : Γ ⊢[PRAAx] bounded z L one)
    (hzc : Γ ⊢[PRAAx] canonical z) (hwc : Γ ⊢[PRAAx] canonical w)
    (hE : Γ ⊢[PRAAx] le one E) (hstep : Γ ⊢[PRAAx] distanceBounded w z A E)
    (hhalf : Γ ⊢[PRAAx] le (two*A) (L*E)) :
    Γ ⊢[PRAAx] bounded (qsub (qsub (evaluate P w) (evaluate P z)) (qmul (qsub w z) (tangent P d z L one)))
      (num 8*M*A*A) ((L*E)*(L*E)) :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (second_order_from_circle P d z w L one A E M hP hzc hwc hL (le_refl one) hE hstep
      (le_congr (by ipra_ring) (.eqRefl _) hhalf) (circle_cap P d L M z hP cap hz))

#print axioms second_order_from_circle
#print axioms disk_second_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowTaylor
