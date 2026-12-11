import IPRADerivations.AnalyticNumberTheory.GRH.Completion.UniformCapPrefix
import IPRADerivations.Analysis.Polynomials.Horner.GaussianContractiveHornerRatioTail
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalValueEquality

/-!
# The change of centre of two consecutive prefix charts

Notation of `UniformCapPrefix`: `prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d` is the low prefix of the
degree `d` of the chart of the long degree `D` of `zeroFreeModel K rb κ r0 Ru Wu Rt Wt` about the
centre `c`, in the chart variable `ζ`, `z = c + μ·ζ`. `UniformCapChart.modelCircle … c μ r Bn Bd`
bounds the model by `Bn/Bd` on the circle `|ζ| = r`; `A ≥ Bn/Bd + 1`.

`UniformCapPrefix.prefix_chart_cap`, `prefix_chart_error` are stated at the points `r·w`,
`|w| ≤ 1/2`, and their error is `(1 + 2·A)/2^(d+1)`. Two things are added here.

## The points of the charts

`FinitePolePilotTransfer.chartOverlap` reads the new chart at `v/8` and the old chart at
`(4 + v)/8`; `FinitePolePilotChain.diskCap` reads a chart at an arbitrary number `ζ` (not
necessarily a canonical code). `point_rescale`: `r·((1/r)·ζ)` and `ζ` have the same canonical
recode, for every number `ζ` and `r ≥ 1`; by
`GaussianRationalValueEquality.evaluation_query_proper` a table has the same value at both, and so
has the model (`model_rescale`). Hence the statements at `r·w` hold at every `ζ` with
`|ζ| ≤ ρ/S`, `J·ρ ≤ r·S` (`prefix_error_at`, `prefix_cap_at`, `prefix_disk_cap`).

## The ratio of the new chart

The continuation asks the change of centre with the error `2^-(k+4+b)` while the degree of the new
chart is `d' = ⌊k/5⌋ ∸ 1`: an error `(1 + 2·A)/2^(d'+1)` of the new chart can not pay it. The new
chart is read on `|ζ| ≤ 1/8`, far inside the circle `|ζ| = r`. With
`GaussianContractiveHornerRatioTail.finite_tail_ratio` the tail of the low prefix at `r·w`,
`|w| ≤ 1/J`, `J ≥ 2`, is `2·A/J^(d+1)`, with no factor that contains the long degree:

* `circle_ratio_tail`: `|P(t·w) − T_d P(t·w)| ≤ 2·A/J^(d+1)` for `|w| ≤ 1/J`, from
  `|P(t·z)| ≤ A` on `|z| = 1`;
* `prefix_error_ratio`: `|zeroFreeModel(c + μ·(r·w)) − prefixChart(r·w)| ≤ (1 + 2·A)/J^(d+1)` for
  `|w| ≤ 1/J`, if `chartErrNum·J^(d+1) ≤ e·e₀·2^(D+1)`;
* `prefix_error_at`: the same at every `ζ` with `|ζ| ≤ ρ/S`, `J·ρ ≤ r·S`.

## The change of centre

* `prefix_overlap`: **`chartOverlap (prefixChart … c' μ D' d') (prefixChart … c μ D d) E`** for
  `c' = c + μ/2`, from the two errors against the one model (`ZeroFreeModelPole.overlap_of_model`):
  the new chart on `|ζ| ≤ 1/8` with the ratio `J ≤ 8·r`, the old chart on `|ζ| ≤ 10/16` with the
  ratio `2` (`2 ≤ r`).

## Where the lengths of the root lists occur

In `chartErrNum` only (`UniformCapChart`), hence only in

    `chartErrNum(D)·2^(d+1) ≤ e·e₀·2^(D+1)`,      `chartErrNum(D')·J^(d'+1) ≤ e·e₀·2^(D'+1)`:

lower bounds on the long degrees `D`, `D'`. The precision relations of the change of centre are

    `(1 + 2·A)·2^(E+1) ≤ 2^(d+1)`,      `(1 + 2·A)·2^(E+1) ≤ J^(d'+1)`

(no list length, no weight bound `M`, no separation). Upper bounds on parameters: `J ≤ 8·r`, and
`r` through the reaches `(U/V)·2r ≤ e/(2F)`, `(U/V)·2r ≤ e₀/(2F₀)`.

Hypotheses (none proved here): `1 ≤ e, F, e₀, F₀, V, Bd`, `2 ≤ J`, `2 ≤ r`, `J ≤ 8·r`, `d ≤ D`,
`d' ≤ D'`, the separations `far`, `far0` at the two centres, `bnd`, `c' = c + μ/2`, `|μ| ≤ U/V`,
the two reaches, `modelCircle` at the two centres, `Bn + Bd ≤ A·Bd`, the two guards and the two
precision relations.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrefixPathOverlap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint radius_multiply
  radius_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same
  norm_from_distance_same distance_symmetric)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalLowerBounds (lower subst_lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr)
open GaussianRationalValueEquality (evaluation_query_proper qmul_right_recode_equal)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open LogDerivGermOverlap (old_point_bound)
open ChartDictionaryAffine (chart_point_shift)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle normalized_coefficient_bounds)
open AnchorGermTruncation (truncatedTable)
open PoleSumChart (polarApart subst_polarApart)
open ZeroFreeModelPole (overlap_of_model)
open ZeroFreeModelAlgebra (zeroFreeModel)
open ZeroFreeModelChart (zeroFreeBounds subst_zeroFreeBounds zeroFreeChart zero_free_chart_length)
open UniformCapChart (modelCircle subst_modelCircle chartErrNum zero_free_chart_error
  zero_free_long_circle half_point)
open UniformCapPrefix (prefixChart subst_prefixChart prefix_chart_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The points of the charts -/

/-- `r·((1/r)·ζ)` and `ζ` have the same canonical recode, for every number `ζ`. -/
theorem point_rescale (r ζ : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] recode (qmul (radiusPoint r one) (qmul (radiusPoint one r) ζ)) ≐ recode ζ := by
  have h1 : Γ ⊢[PRAAx] qmul (radiusPoint r one) (qmul (radiusPoint one r) ζ) ≐
      qmul (radiusPoint one one) ζ :=
    (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
      (qmul_congr
        ((radius_multiply r one one r (le_refl one) hr).eqTrans
          ((radius_congr ((Common.mul_one_right r).eqTrans (one_mul r).eqSymm)
              (.eqRefl (one*r))).eqTrans
            (GaussianEulerIncompleteFactorialDenominator.radius_rescale one one r (le_refl one) hr)))
        (.eqRefl ζ))
  have h2 : Γ ⊢[PRAAx] recode (qmul (radiusPoint one one) ζ) ≐ recode ζ := by
    unfold recode
    ipra_gauss_eq
  exact (recode_congr h1).eqTrans h2

/-- The model at two equal points. -/
theorem model_congr (K rb κ r0 Ru Wu Rt Wt : PTm n) {z z' : PTm n} (hz : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] zeroFreeModel K rb κ r0 Ru Wu Rt Wt z ≐ zeroFreeModel K rb κ r0 Ru Wu Rt Wt z' := by
  ipra_congr (zeroFreeModel (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) : PTm 9) with [.eqRefl K, .eqRefl rb, .eqRefl κ, .eqRefl r0, .eqRefl Ru, .eqRefl Wu,
    .eqRefl Rt, .eqRefl Wt, hz]

/-- The model at `c + μ·(r·((1/r)·ζ))` is the model at `c + μ·ζ`. -/
theorem model_rescale (K rb κ r0 Ru Wu Rt Wt c μ r ζ : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] zeroFreeModel K rb κ r0 Ru Wu Rt Wt
        (qadd c (qmul μ (qmul (radiusPoint r one) (qmul (radiusPoint one r) ζ)))) ≐
      zeroFreeModel K rb κ r0 Ru Wu Rt Wt (qadd c (qmul μ ζ)) :=
  model_congr K rb κ r0 Ru Wu Rt Wt
    (qadd_congr (.eqRefl c) (qmul_right_recode_equal μ _ _ (point_rescale r ζ hr)))

/-- `(1/r)·ζ` for `|ζ| ≤ ρ/S`, `J·ρ ≤ r·S`: at most `1/J`. -/
theorem rescaled_bound (r J ρ S ζ : PTm n) (hr : Γ ⊢[PRAAx] le one r) (hJ : Γ ⊢[PRAAx] le one J)
    (hS : Γ ⊢[PRAAx] le one S) (hρ : Γ ⊢[PRAAx] le (J*ρ) (r*S))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one r) ζ) one J :=
  bounded_radius_mono _ (one*ρ) (r*S) one J (positive_product _ _ hr hS) hJ
    (le_congr (by ipra_ring) (by ipra_ring) hρ)
    (bounded_product _ ζ one r ρ S hr hS (radius_bounded one r hr) hζ)

/-! ### The tail of a low prefix with the ratio of the point -/

/-- **`|P(t·w) − T_d P(t·w)| ≤ 2·A/J^(d+1)` for `|w| ≤ 1/J`, `J ≥ 2`**, from `|P(t·z)| ≤ A` on
`|z| = 1`. No constant contains the degree `D` of the table. -/
theorem circle_ratio_tail (P D d t A J w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (circle : Γ ⊢[PRAAx] evaluatedCircle P t A one)
    (hJ : Γ ⊢[PRAAx] le two J) (hw : Γ ⊢[PRAAx] bounded w one J) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qmul t w)) (evaluate (truncatedTable P D d) (qmul t w))
      (A*succ one*pw one (succ d)) (pw J (succ d)) :=
  distance_congr (.eqRefl _)
    (GaussianPolynomialLowPrefix.original_evaluation P D d (qmul t w) hd).eqSymm (.eqRefl _)
    (.eqRefl _)
    (GaussianContractiveHornerRatioTail.finite_tail_ratio P D d t w A J hP hd
      (normalized_coefficient_bounds P D t A hP circle) hJ hw)

/-- `2·A/J^(d+1)` over the denominator `J^(d+1)`. -/
private theorem tail_ratio (A J d : PTm n) :
    Γ ⊢[PRAAx] le ((A*succ one*pw one (succ d))*pw J (succ d)) ((A*succ one)*pw J (succ d)) :=
  le_congr
    ((congrMul ((congrMul (.eqRefl (A*succ one))
        (GaussianPolynomialPerturbation.one_power (succ d))).eqTrans
      (Common.mul_one_right (A*succ one))) (.eqRefl (pw J (succ d)))).eqSymm)
    (.eqRefl _) (le_refl ((A*succ one)*pw J (succ d)))

/-- **The prefix chart against the model at `r·w`, `|w| ≤ 1/J`**: `(1 + 2·A)/J^(d+1)`, if
`chartErrNum·J^(d+1) ≤ e·e₀·2^(D+1)`. The root counts occur in this guard only: a lower bound on
the long degree `D`. -/
theorem prefix_error_ratio
    (K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A J w : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hBd : Γ ⊢[PRAAx] le one Bd) (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] le d D)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M*pw J (succ d))
      ((e*e₀)*unit (succ D)))
    (hA : Γ ⊢[PRAAx] le (Bn+Bd) (A*Bd))
    (model : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd)
    (hw : Γ ⊢[PRAAx] bounded w one J) :
    Γ ⊢[PRAAx] distanceBounded
      (zeroFreeModel K rb κ r0 Ru Wu Rt Wt (qadd c (qmul μ (qmul (radiusPoint r one) w))))
      (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) (qmul (radiusPoint r one) w))
      (one+A*succ one) (pw J (succ d)) :=
  let hJ1 : Γ ⊢[PRAAx] le one J := le_trans Common.one_le_two hJ
  let hPJ : Γ ⊢[PRAAx] le one (pw J (succ d)) := pw_one_le hJ1 _
  let hDn : Γ ⊢[PRAAx] le one ((e*e₀)*unit (succ D)) :=
    positive_product _ _ (positive_product _ _ he he₀) (unit_positive _)
  let guard1 : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M) ((e*e₀)*unit (succ D)) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (chartErrNum Ru Rt D e F e₀ F₀ M) hPJ)) guard
  let hw2 : Γ ⊢[PRAAx] bounded w one two :=
    bounded_radius_mono _ _ _ _ _ hJ1 Common.one_le_two
      (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hJ) hw
  distance_triangle_same _ _ _ one (A*succ one) (pw J (succ d)) hPJ
    (distance_radius_mono _ _ _ _ one (pw J (succ d)) hDn hPJ
      (le_congr (.eqRefl _) (one_mul _).eqSymm guard)
      (zero_free_chart_error K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r _ he hF he₀ hF₀ hV hr
        far far0 bnd hμ reach reach₀ (half_point r w hw2)))
    (distance_radius_mono _ _ _ _ (A*succ one) (pw J (succ d)) hPJ hPJ (tail_ratio A J d)
      (circle_ratio_tail _ D d _ A J w (zero_free_chart_length K rb κ r0 Ru Wu Rt Wt c μ D) hd
        (zero_free_long_circle K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r Bn Bd A he hF he₀
          hF₀ hV hr hBd far far0 bnd hμ reach reach₀ guard1 hA model) hJ hw))

/-- **The prefix chart against the model at a point `ζ` of `|ζ| ≤ ρ/S`, `J·ρ ≤ r·S`**:
`(1 + 2·A)/J^(d+1)`. The point `ζ` is an arbitrary number. -/
theorem prefix_error_at
    (K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A J ρ S ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hBd : Γ ⊢[PRAAx] le one Bd) (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] le d D)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M*pw J (succ d))
      ((e*e₀)*unit (succ D)))
    (hA : Γ ⊢[PRAAx] le (Bn+Bd) (A*Bd))
    (model : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd)
    (hS : Γ ⊢[PRAAx] le one S) (hρ : Γ ⊢[PRAAx] le (J*ρ) (r*S))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] distanceBounded (zeroFreeModel K rb κ r0 Ru Wu Rt Wt (qadd c (qmul μ ζ)))
      (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) ζ) (one+A*succ one) (pw J (succ d)) :=
  distance_congr (model_rescale K rb κ r0 Ru Wu Rt Wt c μ r ζ hr)
    (evaluation_query_proper _ _ _ (point_rescale r ζ hr)) (.eqRefl _) (.eqRefl _)
    (prefix_error_ratio K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A J
      (qmul (radiusPoint one r) ζ) he hF he₀ hF₀ hV hr hBd hJ hd far far0 bnd hμ reach reach₀
      guard hA model
      (rescaled_bound r J ρ S ζ hr (le_trans Common.one_le_two hJ) hS hρ hζ))

/-! ### The cap at an arbitrary point -/

/-- **The cap of the prefix chart at a point `ζ` of `|ζ| ≤ ρ/S`, `2·ρ ≤ r·S`: `4·A`.** -/
theorem prefix_cap_at
    (K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A ρ S ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hBd : Γ ⊢[PRAAx] le one Bd) (hd : Γ ⊢[PRAAx] le d D)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M) ((e*e₀)*unit (succ D)))
    (hA : Γ ⊢[PRAAx] le (Bn+Bd) (A*Bd))
    (model : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd)
    (hS : Γ ⊢[PRAAx] le one S) (hρ : Γ ⊢[PRAAx] le (two*ρ) (r*S))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] bounded (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) ζ)
      (A*succ one+A*succ one) one :=
  bound_congr (evaluation_query_proper _ _ _ (point_rescale r ζ hr)) (.eqRefl _) (.eqRefl _)
    (prefix_chart_cap K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A
      (qmul (radiusPoint one r) ζ) he hF he₀ hF₀ hV hr hBd hd far far0 bnd hμ reach reach₀ guard
      hA model (rescaled_bound r two ρ S ζ hr Common.one_le_two hS hρ hζ))

/-- **The cap of the prefix chart on the disk `|ζ| ≤ ρ/S`, `2·ρ ≤ r·S`**, in the format of the
continuation: every `Aq ≥ 4·A`. No list length occurs in the cap. -/
theorem prefix_disk_cap
    (K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A ρ S Aq : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hBd : Γ ⊢[PRAAx] le one Bd) (hd : Γ ⊢[PRAAx] le d D)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M) ((e*e₀)*unit (succ D)))
    (hA : Γ ⊢[PRAAx] le (Bn+Bd) (A*Bd))
    (model : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd)
    (hS : Γ ⊢[PRAAx] le one S) (hρ : Γ ⊢[PRAAx] le (two*ρ) (r*S))
    (hAq : Γ ⊢[PRAAx] le (A*succ one+A*succ one) Aq) :
    Γ ⊢[PRAAx] diskCap (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) ρ S Aq one := by
  unfold diskCap
  ipra_enter [hζ] with [he, hF, he₀, hF₀, hV, hr, hBd, hd, far, far0, bnd, hμ, reach, reach₀,
    guard, hA, model, hS, hρ, hAq] using [subst_bounded, subst_radiusPoint, subst_prefixChart,
    subst_zeroFreeBounds, subst_polarApart, subst_modelCircle, subst_length, subst_unit,
    subst_lower]
  exact GaussianCoefficientNameBounds.bounded_radius_mono_one hAq
    (prefix_cap_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF he₀ hF₀ hV hr
      hBd hd far far0 bnd hμ reach reach₀ guard hA model hS hρ hζ)

/-! ### The change of centre -/

/-- The change of centre at one chart point, the new chart read on `|ζ| ≤ 1/8`. -/
theorem prefix_overlap_point
    (K rb κ r0 Ru Wu Rt Wt c c' μ D D' d d' e F e₀ F₀ M U V r Bn Bd A J E v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hBd : Γ ⊢[PRAAx] le one Bd) (hJ : Γ ⊢[PRAAx] le two J) (hr : Γ ⊢[PRAAx] le two r)
    (hJr : Γ ⊢[PRAAx] le J (num 8*r))
    (hd : Γ ⊢[PRAAx] le d D) (hd' : Γ ⊢[PRAAx] le d' D')
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far' : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c' e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (far0' : Γ ⊢[PRAAx] lower (qsub c' r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul μ LogDerivGermOverlap.half) ≐ c')
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M*unit (succ d))
      ((e*e₀)*unit (succ D)))
    (guard' : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D' e F e₀ F₀ M*pw J (succ d'))
      ((e*e₀)*unit (succ D')))
    (hA : Γ ⊢[PRAAx] le (Bn+Bd) (A*Bd))
    (model : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd)
    (model' : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c' μ r Bn Bd)
    (prec : Γ ⊢[PRAAx] le ((one+A*succ one)*unit (succ E)) (unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le ((one+A*succ one)*unit (succ E)) (pw J (succ d')))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c' μ D' d') (qmul (radiusPoint one (num 8)) v))
      (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit E) :=
  let h8 : Γ ⊢[PRAAx] le one (num 8) := by ipra_pos
  let h16 : Γ ⊢[PRAAx] le one (num 16) := by ipra_pos
  let hr1 : Γ ⊢[PRAAx] le one r := le_trans Common.one_le_two hr
  let hz : Γ ⊢[PRAAx] qadd c' (qmul μ (qmul (radiusPoint one (num 8)) v)) ≐
      qadd c (qmul μ (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) :=
    (qadd_congr hstep.eqSymm (.eqRefl _)).eqTrans (chart_point_shift c μ v).eqSymm
  overlap_of_model _ _ _ _ (one+A*succ one) (pw J (succ d')) (unit (succ d)) E
    (pw_one_le (le_trans Common.one_le_two hJ) _) (unit_positive _)
    (model_congr K rb κ r0 Ru Wu Rt Wt hz)
    (prefix_error_at K rb κ r0 Ru Wu Rt Wt c' μ D' d' e F e₀ F₀ M U V r Bn Bd A J (one*one)
      (num 8*one) _ he hF he₀ hF₀ hV hr1 hBd hJ hd' far' far0' bnd hμ reach reach₀ guard' hA
      model' (positive_product _ _ h8 (le_refl one))
      (le_congr (by ipra_ring) (by ipra_ring) hJr)
      (bounded_product _ v one (num 8) one one h8 (le_refl one) (radius_bounded one (num 8) h8)
        hv))
    (prefix_error_at K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A two (num 10)
      (num 16) _ he hF he₀ hF₀ hV hr1 hBd (le_refl two) hd far far0 bnd hμ reach reach₀ guard hA
      model h16
      (le_trans (by ipra_le 12 : Γ ⊢[PRAAx] le (two*num 10) (two*num 16))
        (mul_le_mul_right (num 16) hr))
      (old_point_bound v hv))
    prec' prec

/-- **The change of centre of two consecutive prefix charts.** If `c' = c + μ/2`, the hypotheses of
the long charts hold at both centres, the model is at most `Bn/Bd` on the circles `|ζ| = r` of both
charts, `A ≥ Bn/Bd + 1`, `2 ≤ r`, `2 ≤ J ≤ 8·r`, the long degrees satisfy
`chartErrNum(D)·2^(d+1) ≤ e·e₀·2^(D+1)`, `chartErrNum(D')·J^(d'+1) ≤ e·e₀·2^(D'+1)`, and
`(1 + 2·A)·2^(E+1) ≤ 2^(d+1)`, `(1 + 2·A)·2^(E+1) ≤ J^(d'+1)`, then the prefix chart of the degree
`d'` at `c'` and the prefix chart of the degree `d` at `c` satisfy the change of centre with the
error `2^-E`. The lengths of the root lists occur in the two guards only. -/
theorem prefix_overlap
    (K rb κ r0 Ru Wu Rt Wt c c' μ D D' d d' e F e₀ F₀ M U V r Bn Bd A J E : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hBd : Γ ⊢[PRAAx] le one Bd) (hJ : Γ ⊢[PRAAx] le two J) (hr : Γ ⊢[PRAAx] le two r)
    (hJr : Γ ⊢[PRAAx] le J (num 8*r))
    (hd : Γ ⊢[PRAAx] le d D) (hd' : Γ ⊢[PRAAx] le d' D')
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far' : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c' e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (far0' : Γ ⊢[PRAAx] lower (qsub c' r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul μ LogDerivGermOverlap.half) ≐ c')
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M*unit (succ d))
      ((e*e₀)*unit (succ D)))
    (guard' : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D' e F e₀ F₀ M*pw J (succ d'))
      ((e*e₀)*unit (succ D')))
    (hA : Γ ⊢[PRAAx] le (Bn+Bd) (A*Bd))
    (model : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd)
    (model' : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c' μ r Bn Bd)
    (prec : Γ ⊢[PRAAx] le ((one+A*succ one)*unit (succ E)) (unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le ((one+A*succ one)*unit (succ E)) (pw J (succ d'))) :
    Γ ⊢[PRAAx] chartOverlap (prefixChart K rb κ r0 Ru Wu Rt Wt c' μ D' d')
      (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) E := by
  unfold chartOverlap
  ipra_enter [hv] with [he, hF, he₀, hF₀, hV, hBd, hJ, hr, hJr, hd, hd', far, far', far0, far0',
    bnd, hstep, hμ, reach, reach₀, guard, guard', hA, model, model', prec, prec'] using
    [subst_bounded, subst_radiusPoint, subst_prefixChart, subst_zeroFreeBounds, subst_polarApart,
    subst_modelCircle, subst_length, subst_unit, subst_lower]
  exact prefix_overlap_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF
    he₀ hF₀ hV hBd hJ hr hJr hd hd' far far' far0 far0' bnd hstep hμ reach reach₀ guard guard' hA
    model model' prec prec' hv

#print axioms point_rescale
#print axioms circle_ratio_tail
#print axioms prefix_error_ratio
#print axioms prefix_error_at
#print axioms prefix_cap_at
#print axioms prefix_disk_cap
#print axioms prefix_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrefixPathOverlap
