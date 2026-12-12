import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumChartZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure

/-!
# The germs of the model without partial fractions at `s = 0`

Notation of `ZeroFreeModelAlgebra`: in the chart coordinate `z` (the point `s = 0` at `r0`, the
point `β` at `rb`),

  `zeroFreeModel K rb κ r0 Ru Wu Rt Wt z
      = K/(z − rb) + κ/(z − r0) + (1/(z − r0))·(Σ_t Wt_i/(z − Rt_i) + Σ_u Wu_i/(z − Ru_i))`.

By `ZeroFreeModelAlgebra.zero_free_eq_reference` this is the reference model `Ψ` (`chartModel`) when
the weights are the reduced weights `±(1/f)/(r1 − p)` of the root lists and `κ = G(1)`.

## The chart

For a centre `c`, a step vector `μ` and a degree `d`:

  `zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d
      = poleChart K rb + poleChart κ r0 + T_d(poleChart 1 r0 · reducedChart)`,

where `poleChart a r = ZeroFreeModelPole.poleChart a r c μ d` is the chart of `a/(z − r)`,
`reducedChart = PoleSumChart.polarChart 0 rb 0 r0 Ru Wu Rt Wt c μ d` is the chart of the two weighted
pole sums (the chart of `PoleSumChart` with its two scalars zero: `reduced_model_eq`), and `T_d` is
the truncation of the exact product to the degree `d` (`AnchorGermProduct.truncatedProduct`). The
factor `1/(z − r0)` is one explicit factor: no weight is divided by `r0 − p`.

Hypotheses at a centre: `far : polarApart rb r0 Ru Rt c e F` (the centre at distance at least `e/F`
from every root, from `rb` and from `r0`: the hypothesis of the charts of `PoleSumChart`),
`far0 : lower (c − r0) e₀ F₀` (the separation of the centre from `r0` with its own constants: on a
path in `Re s ≥ 1/2`, `e₀/F₀ = 1/2`), `bnd : zeroFreeBounds K κ Ru Wu Rt Wt M` (`|Wt_i|, |Wu_i|, |K|,
|κ| ≤ M`). With `A = polarRadius Ru Rt F M`, `C = polarCap Ru Rt F M`:

* `zero_free_chart_length`, `zero_free_chart_evaluation`;
* `product_cap_uniform`: the truncated product of two tables of degree `d` capped by `Ag`, `Ah` on
  `|ζ| ≤ R`, `2r ≤ R`, is capped by `2·Ag·Ah` on `|ζ| ≤ r`, for every degree (no guard: the discarded
  tail is at most `d·Ag·Ah/2^(d+1) ≤ Ag·Ah`);
* `zero_free_radius_cap`: `|zeroFreeChart(ζ)| ≤ Aq` on `|ζ| ≤ 64` for every
  `Aq ≥ M·3F + M·3F₀ + 2·A0·AR`, `A0 ≥ 3F₀`, `AR ≥ C`, if `(U/V)·128 ≤ e/(2F)` and
  `(U/V)·128 ≤ e₀/(2F₀)`;
* `zero_free_overlap`: **the change of centre** with error `2^-E`, from `c' = c + μ/2`, the
  hypotheses at both centres, `2(A0 + AR) ≤ 2^kb`, the precision relations

      `A·2^(E+kb+3) ≤ e·2^(d+1)`,   `A·2^(E+kb+3) ≤ e·J^(d'+1)`,
      `M·2F₀·2^(E+kb+3) ≤ e₀·2^(d+1)`,   `M·2F₀·2^(E+kb+3) ≤ e₀·J^(d'+1)`

  and the guards of the truncation `d·A0·AR·2^(E+3) ≤ 2^(d+1)`, `d'·A0·AR·2^(E+3) ≤ 128^(d'+1)`;
* `zero_free_chart_zero`: **the value at the centre.**
  `|zeroFreeModel(c) − zeroFreeChart(0)| ≤ N/(e·e₀·J^(d+1))`,
  `N = M·2F·e₀ + M·2F₀·e + F₀·A + 2F₀·C` (`centreNum`).

Not proved here: the separations at each centre, the bounds `zeroFreeBounds`, `1 ≤ M`, the step
equation, the bound of `μ`, the reaches, `2 ≤ J`, the precision relations and the guards are
hypotheses. No hypothesis mentions the separation of a root from `r0` or a value at `r0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalHorner (evaluate positive_product qadd qmul qzero canonical)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (reciprocal qone qone_bounded bound_congr bounded_product)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open FinitePolePilotChain (diskCap disk_cap_at)
open FinitePolePilotTransfer (chartOverlap)
open ChartDictionaryGerms (sumTable sum_length sum_evaluation sum_disk_cap sum_overlap productTable
  product_table_length)
open TubeMarksNodes (factorsApart)
open ModelGermPole (unit_succ)
open AnchorGermTruncation (truncation_tail)
open AnchorGermProduct (truncatedProduct product_length wide_product_cap)
open ModelJoinTruncation (product_overlap_sharp)
open PoleSumAlgebra (poleSum polarModel)
open PoleSumGerm (weightsBounded)
open PoleSumChart (polarApart polarBounds polarRadius polarCap polarChart polar_chart_length
  polar_chart_evaluation polar_germ_cap_point polar_overlap)
open PoleSumStage (polar_radius_cap)
open PoleSumChartZero (truncated_product_zero polar_chart_zero)
open ZeroFreeModelPole (poleChart pole_chart_length pole_radius_cap pole_overlap pole_chart_zero)
open ZeroFreeModelAlgebra (zeroFreeModel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The hypotheses -/

/-- `|Wt_i| ≤ M`, `|Wu_i| ≤ M`, `|K| ≤ M`, `|κ| ≤ M`. -/
def zeroFreeBounds (K κ Ru Wu Rt Wt M : PTm n) : Fm PTm n :=
  weightsBounded Wt (length Rt) M ⋏ weightsBounded Wu (length Ru) M ⋏ bounded K M one ⋏
    bounded κ M one

ipra_subst zeroFreeBounds

/-- The bounds of the reduced chart: the weights, and the two scalars zero. -/
theorem reduced_bounds (K κ Ru Wu Rt Wt M : PTm n)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) :
    Γ ⊢[PRAAx] polarBounds qzero qzero Ru Wu Rt Wt M := by
  unfold polarBounds
  exact .andI bnd.andE₁ (.andI bnd.andE₂.andE₁
    (.andI (GaussianMonicResidualRadius.zero_bounded M one (le_refl one))
      (GaussianMonicResidualRadius.zero_bounded M one (le_refl one))))

/-- The pole-sum model with its two scalars zero is the sum of the two weighted pole sums. -/
theorem reduced_model_eq (rb r0 Ru Wu Rt Wt z : PTm n) :
    Γ ⊢[PRAAx] polarModel qzero rb qzero r0 Ru Wu Rt Wt z ≐
      qadd (poleSum Rt Wt (length Rt) z) (poleSum Ru Wu (length Ru) z) := by
  unfold polarModel
  generalize poleSum Rt Wt (length Rt) z = a
  generalize poleSum Ru Wu (length Ru) z = b
  ipra_gauss_eq

/-! ### The chart -/

/-- The chart of the model without partial fractions at `s = 0`: the charts of `K/(z − rb)` and of
`κ/(z − r0)`, plus the truncated product of the chart of `1/(z − r0)` and the chart of the two
weighted pole sums. -/
def zeroFreeChart (K rb κ r0 Ru Wu Rt Wt c μ d : PTm n) : PTm n :=
  sumTable (sumTable (poleChart K rb c μ d) (poleChart κ r0 c μ d) d)
    (truncatedProduct (poleChart qone r0 c μ d) (polarChart qzero rb qzero r0 Ru Wu Rt Wt c μ d)
      d d d) d

ipra_subst zeroFreeChart [ModelJoinProduct.subst_truncatedProduct]

theorem zero_free_chart_length (K rb κ r0 Ru Wu Rt Wt c μ d : PTm n) :
    Γ ⊢[PRAAx] length (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) ≐ succ d :=
  sum_length _ _ d

/-- The value of the chart: the sum of the values of its three parts. -/
theorem zero_free_chart_evaluation (K rb κ r0 Ru Wu Rt Wt c μ d ζ : PTm n) :
    Γ ⊢[PRAAx] evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) ζ ≐
      qadd (qadd (evaluate (poleChart K rb c μ d) ζ) (evaluate (poleChart κ r0 c μ d) ζ))
        (evaluate (truncatedProduct (poleChart qone r0 c μ d)
          (polarChart qzero rb qzero r0 Ru Wu Rt Wt c μ d) d d d) ζ) :=
  (sum_evaluation _ _ d ζ (sum_length _ _ d) (product_length _ _ _ _ _)).eqTrans
    (qadd_congr (sum_evaluation _ _ d ζ (pole_chart_length K rb c μ d) (pole_chart_length κ r0 c μ d))
      (.eqRefl _))

/-! ### A cap of a truncated product that does not grow with the degree -/

private theorem tail_count (d : PTm n) : Γ ⊢[PRAAx] le (monus (d+d) d) (unit (succ d)) :=
  le_trans (Common.monus_le_self (d+d) d)
    (le_congr (by ipra_ring) (unit_succ d).eqSymm
      (mul_le_mul_left two (le_trans (le_succ_self d) (RationalClosure.succ_le_two_pow d))))

/-- **The truncated product at a point of `|ζ| ≤ r`**, from the caps of the factors on `|ζ| ≤ R`,
`2r ≤ R`: at most `2·Ag·Ah`, for every degree. -/
theorem product_cap_point (G H d Ag Ah r R w : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (wG : Γ ⊢[PRAAx] diskCap G R one Ag one) (wH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (hw : Γ ⊢[PRAAx] bounded w r one) :
    Γ ⊢[PRAAx] bounded (evaluate (truncatedProduct G H d d d) w) (two*(Ag*Ah)) one :=
  let h11 := positive_product one one (le_refl one) (le_refl one)
  let wide := wide_product_cap G H d d R Ag Ah one one hG hH (le_refl one) (le_refl one) wG wH
  bounded_radius_mono _ (Ag*Ah+Ag*Ah) (one*one) (two*(Ag*Ah)) one h11 (le_refl one)
    (le_congr (by ipra_ring) (by ipra_ring) (le_refl (Ag*Ah+Ag*Ah)))
    (norm_from_distance_same h11
      (distance_symmetric _ _ _ _ h11
        (distance_radius_mono _ _ _ _ (Ag*Ah) (one*one)
          (positive_product _ _ h11 (unit_positive _)) h11
          (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (Ag*Ah) (tail_count d)))
          (truncation_tail (productTable G H d d) (d+d) d w (Ag*Ah) (one*one) r R
            (product_table_length G H d d)
            (GaussianRationalPolynomialProduct.product_canonical G H d d)
            (le_add_right d d) h11 hr hR wide hw)))
      (disk_cap_at _ _ _ _ _ w wide (bounded_radius_mono_one (A := r) (by ipra_le sl hR + 𝔞 r) hw)))

/-- **A cap of a truncated product on `|ζ| ≤ r` that does not grow with the degree.** -/
theorem product_cap_uniform (G H d Ag Ah r R : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d) (hH : Γ ⊢[PRAAx] length H ≐ succ d)
    (hr : Γ ⊢[PRAAx] le one r) (hR : Γ ⊢[PRAAx] le (two*r) R)
    (wG : Γ ⊢[PRAAx] diskCap G R one Ag one) (wH : Γ ⊢[PRAAx] diskCap H R one Ah one) :
    Γ ⊢[PRAAx] diskCap (truncatedProduct G H d d d) r one (two*(Ag*Ah)) one := by
  unfold diskCap
  ipra_enter [hw] with [hG, hH, hr, hR, wG, wH] using [ModelJoinProduct.subst_truncatedProduct]
  exact product_cap_point _ _ _ _ _ _ _ (var 0) hG hH hr hR wG wH hw

/-- A cap on `|ζ| ≤ 128` is a cap on the unit disk, with any larger bound. -/
theorem unit_of_wide (C A A' : PTm n) (hA : Γ ⊢[PRAAx] le A A')
    (h : Γ ⊢[PRAAx] diskCap C (num 128) one A one) : Γ ⊢[PRAAx] diskCap C one one A' one := by
  unfold diskCap
  ipra_enter [hw] with [hA, h]
  exact bounded_radius_mono_one hA
    (disk_cap_at _ _ _ _ _ (var 0) h (bounded_radius_mono_one (by ipra_pos) hw))

/-! ### The caps -/

/-- `(U/V)·128 ≤ e/(2F)` gives `(U/V)·64 ≤ e/(2F)`. -/
theorem reach_half (U V e F : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (e*(V*one))) :
    Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)) := by
  ipra_le sl reach + 128 * 𝔞 U * 𝔞 F

/-- `(U/V)·128 ≤ e/(2F)` gives `(U/V)·(3/4) ≤ e/(2F)`. -/
theorem reach_chain (U V e F : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (e*(V*one))) :
    Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)) := by
  ipra_le sl reach + 250 * 𝔞 U * 𝔞 F + 3 * 𝔞 e * 𝔞 V

/-- The cap of the chart of `1/(z − r0)` on `|ζ| ≤ 128`. -/
theorem unit_pole_cap (r0 c μ d e₀ F₀ U V A0 : PTm n)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach₀ : Γ ⊢[PRAAx] le (U*num 128*(two*F₀)) (e₀*(V*one)))
    (hA0 : Γ ⊢[PRAAx] le (one*(num 3*F₀)) A0) :
    Γ ⊢[PRAAx] diskCap (poleChart qone r0 c μ d) (num 128) one A0 one :=
  pole_radius_cap qone r0 c μ d e₀ F₀ one U V (num 128) A0 he₀ hF₀ hV far0 qone_bounded hμ reach₀ hA0

/-- The cap of the chart of the two weighted pole sums on `|ζ| ≤ 128`. -/
theorem reduced_cap (K rb κ r0 Ru Wu Rt Wt c μ d e F M U V AR : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (e*(V*one)))
    (hAR : Γ ⊢[PRAAx] le (polarCap Ru Rt F M) AR) :
    Γ ⊢[PRAAx] diskCap (polarChart qzero rb qzero r0 Ru Wu Rt Wt c μ d) (num 128) one AR one :=
  polar_radius_cap qzero rb qzero r0 Ru Wu Rt Wt c μ d e F M U V (num 128) AR he hF hV far
    (reduced_bounds K κ Ru Wu Rt Wt M bnd) hμ reach hAR

/-- **The cap of the chart on `|ζ| ≤ 64`, with denominator one**: every
`Aq ≥ M·3F + M·3F₀ + 2·A0·AR` with `A0 ≥ 3F₀`, `AR ≥ polarCap`. -/
theorem zero_free_radius_cap (K rb κ r0 Ru Wu Rt Wt c μ d e F e₀ F₀ M U V A0 AR Aq : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*num 128*(two*F₀)) (e₀*(V*one)))
    (hA0 : Γ ⊢[PRAAx] le (one*(num 3*F₀)) A0)
    (hAR : Γ ⊢[PRAAx] le (polarCap Ru Rt F M) AR)
    (hA : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F₀))+two*(A0*AR)) Aq) :
    Γ ⊢[PRAAx] diskCap (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) (num 64) one Aq one :=
  AgreementChainModel.disk_cap_mono _ _ _ ((M*(num 3*F)+M*(num 3*F₀))+two*(A0*AR)) one Aq one
    (le_refl one) (le_refl one) (mul_le_mul_right one hA)
    (sum_disk_cap _ _ d (num 64) one _ _ one (sum_length _ _ d) (product_length _ _ _ _ _)
      (le_refl one)
      (sum_disk_cap _ _ d (num 64) one _ _ one (pole_chart_length K rb c μ d)
        (pole_chart_length κ r0 c μ d) (le_refl one)
        (pole_radius_cap K rb c μ d e F M U V (num 64) _ he hF hV far.andE₂.andE₂.andE₁
          bnd.andE₂.andE₂.andE₁ hμ (reach_half U V e F reach) (le_refl _))
        (pole_radius_cap κ r0 c μ d e₀ F₀ M U V (num 64) _ he₀ hF₀ hV far0
          bnd.andE₂.andE₂.andE₂ hμ (reach_half U V e₀ F₀ reach₀) (le_refl _)))
      (product_cap_uniform _ _ d A0 AR (num 64) (num 128) (pole_chart_length qone r0 c μ d)
        (polar_chart_length _ _ _ _ _ _ _ _ _ _ _) (by ipra_pos) (by ipra_le 0)
        (unit_pole_cap r0 c μ d e₀ F₀ U V A0 he₀ hF₀ hV far0 hμ reach₀ hA0)
        (reduced_cap K rb κ r0 Ru Wu Rt Wt c μ d e F M U V AR he hF hV far bnd hμ reach hAR)))

/-! ### The change of centre -/

private theorem prec_lower (X Y p q B : PTm n) (hX : Γ ⊢[PRAAx] le X Y) (hp : Γ ⊢[PRAAx] le p q)
    (h : Γ ⊢[PRAAx] le (Y*unit (succ q)) B) : Γ ⊢[PRAAx] le (X*unit (succ p)) B :=
  le_trans (Common.mul_le_mul hX
    (pw_le_pw_exp Common.one_le_two (Common.succ_le_succ hp))) h

/-- **The change of centre of the charts of the model without partial fractions at `s = 0`**, with
error `2^-E`. -/
theorem zero_free_overlap
    (K rb κ r0 Ru Wu Rt Wt c c' μ d d' e F e₀ F₀ M U V J A0 AR kb E : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hJ : Γ ⊢[PRAAx] le two J) (hV : Γ ⊢[PRAAx] le one V) (hM : Γ ⊢[PRAAx] le one M)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far' : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c' e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (far0' : Γ ⊢[PRAAx] lower (qsub c' r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul μ LogDerivGermOverlap.half) ≐ c')
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*num 128*(two*F₀)) (e₀*(V*one)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (reachJ₀ : Γ ⊢[PRAAx] le (U*(J*F₀)) (e₀*(V*num 8)))
    (hA0 : Γ ⊢[PRAAx] le (one*(num 3*F₀)) A0)
    (hAR : Γ ⊢[PRAAx] le (polarCap Ru Rt F M) AR)
    (hB : Γ ⊢[PRAAx] le (two*(A0+AR)) (unit kb))
    (prec : Γ ⊢[PRAAx] le (polarRadius Ru Rt F M*unit (succ (succ (succ E)+kb))) (e*unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le (polarRadius Ru Rt F M*unit (succ (succ (succ E)+kb)))
      (e*pw J (succ d')))
    (prec₀ : Γ ⊢[PRAAx] le ((M*(two*F₀))*unit (succ (succ (succ E)+kb))) (e₀*unit (succ d)))
    (prec₀' : Γ ⊢[PRAAx] le ((M*(two*F₀))*unit (succ (succ (succ E)+kb))) (e₀*pw J (succ d')))
    (guard' : Γ ⊢[PRAAx] le (monus (d'+d') d'*(A0*AR)*unit (succ (succ (succ E))))
      ((one*one)*pw (num 128) (succ d')))
    (guard : Γ ⊢[PRAAx] le (monus (d+d) d*(A0*AR)*unit (succ (succ (succ E))))
      ((one*one)*unit (succ d))) :
    Γ ⊢[PRAAx] chartOverlap (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c' μ d')
      (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) E :=
  let hp : Γ ⊢[PRAAx] le (succ (succ E)) (succ (succ E)+kb) := le_add_right _ _
  let hKR : Γ ⊢[PRAAx] le (M*(two*F)) (polarRadius Ru Rt F M) := le_add_left _ _
  let h1M : Γ ⊢[PRAAx] le (one*(two*F₀)) (M*(two*F₀)) := mul_le_mul_right _ hM
  let rbnd := reduced_bounds K κ Ru Wu Rt Wt M bnd
  let capP' := unit_pole_cap r0 c' μ d' e₀ F₀ U V A0 he₀ hF₀ hV far0' hμ reach₀ hA0
  let capP := unit_pole_cap r0 c μ d e₀ F₀ U V A0 he₀ hF₀ hV far0 hμ reach₀ hA0
  let capR' := reduced_cap K rb κ r0 Ru Wu Rt Wt c' μ d' e F M U V AR he hF hV far' bnd hμ reach hAR
  let capR := reduced_cap K rb κ r0 Ru Wu Rt Wt c μ d e F M U V AR he hF hV far bnd hμ reach hAR
  sum_overlap _ _ d' _ _ d E (sum_length _ _ d') (product_length _ _ _ _ _) (sum_length _ _ d)
    (product_length _ _ _ _ _)
    (sum_overlap _ _ d' _ _ d (succ E) (pole_chart_length K rb c' μ d')
      (pole_chart_length κ r0 c' μ d') (pole_chart_length K rb c μ d) (pole_chart_length κ r0 c μ d)
      (pole_overlap K rb c c' μ d d' e F M U V J (succ (succ E)) he hF hJ hV far.andE₂.andE₂.andE₁
        far'.andE₂.andE₂.andE₁ bnd.andE₂.andE₂.andE₁ hstep hμ (reach_chain U V e F reach) reachJ
        (prec_lower _ _ _ _ _ hKR hp prec) (prec_lower _ _ _ _ _ hKR hp prec'))
      (pole_overlap κ r0 c c' μ d d' e₀ F₀ M U V J (succ (succ E)) he₀ hF₀ hJ hV far0 far0'
        bnd.andE₂.andE₂.andE₂ hstep hμ (reach_chain U V e₀ F₀ reach₀) reachJ₀
        (prec_lower _ _ _ _ _ (le_refl _) hp prec₀) (prec_lower _ _ _ _ _ (le_refl _) hp prec₀')))
    (product_overlap_sharp _ _ d' _ _ d (A0+AR) kb (succ E) (num 128) (num 128) A0 AR
      (pole_chart_length qone r0 c' μ d') (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
      (pole_chart_length qone r0 c μ d) (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)
      (unit_of_wide _ A0 (A0+AR) (le_add_right A0 AR) capP')
      (unit_of_wide _ AR (A0+AR) (le_add_left AR A0) capR) hB
      (pole_overlap qone r0 c c' μ d d' e₀ F₀ one U V J (succ (succ E)+kb) he₀ hF₀ hJ hV far0 far0'
        qone_bounded hstep hμ (reach_chain U V e₀ F₀ reach₀) reachJ₀
        (prec_lower _ _ _ _ _ h1M (le_refl _) prec₀) (prec_lower _ _ _ _ _ h1M (le_refl _) prec₀'))
      (polar_overlap qzero rb qzero r0 Ru Wu Rt Wt c c' μ d d' e F M U V J (succ (succ E)+kb)
        he hF hJ hV far far' rbnd hstep hμ (reach_chain U V e F reach) reachJ prec prec')
      (by ipra_pos) (by ipra_le 0) (by ipra_le 126) capP' capR' capP capR guard' guard)

/-! ### The value at the centre -/

/-- The numerator of the error of the chart at the centre, over `e·e₀·J^(d+1)`:
`M·2F·e₀ + M·2F₀·e + F₀·A + 2F₀·C`. -/
abbrev centreNum (Ru Rt e F e₀ F₀ M : PTm n) : PTm n :=
  (((M*(two*F))*e₀+(M*(two*F₀))*e)+F₀*polarRadius Ru Rt F M)+(one*(two*F₀))*polarCap Ru Rt F M

private theorem centre_identity (a b a' b' u m ρ p : PTm n) :
    Γ ⊢[PRAAx]
      qadd (qadd (qadd (qsub a a') (qsub b b')) (qmul u (qsub m ρ)))
        (qmul (qsub (qmul qone u) p) ρ) ≐
      qsub (qadd (qadd a b) (qmul u m)) (qadd (qadd a' b') (qmul p ρ)) := by
  ipra_gauss_eq

/-- **The chart at zero against the model at the centre**:
`|zeroFreeModel(c) − zeroFreeChart(0)| ≤ N/(e·e₀·J^(d+1))` for every `J ≥ 2`. -/
theorem zero_free_chart_zero (K rb κ r0 Ru Wu Rt Wt c μ d e F e₀ F₀ M J : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) :
    Γ ⊢[PRAAx] distanceBounded (zeroFreeModel K rb κ r0 Ru Wu Rt Wt c)
      (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) qzero)
      (centreNum Ru Rt e F e₀ F₀ M) ((e*e₀)*pw J (succ d)) :=
  let P := pw J (succ d)
  let hP : Γ ⊢[PRAAx] le one P := pw_one_le (le_trans Common.one_le_two hJ) _
  let hD : Γ ⊢[PRAAx] le one ((e*e₀)*P) := positive_product _ _ (positive_product _ _ he he₀) hP
  let heP : Γ ⊢[PRAAx] le one (e*P) := positive_product _ _ he hP
  let he₀P : Γ ⊢[PRAAx] le one (e₀*P) := positive_product _ _ he₀ hP
  let rbnd := reduced_bounds K κ Ru Wu Rt Wt M bnd
  let u := reciprocal (qsub c r0)
  let ρ := evaluate (polarChart qzero rb qzero r0 Ru Wu Rt Wt c μ d) qzero
  let hρ : Γ ⊢[PRAAx] bounded ρ (polarCap Ru Rt F M) e :=
    bound_congr (polar_chart_evaluation qzero rb qzero r0 Ru Wu Rt Wt c μ d qzero).eqSymm (.eqRefl _)
      (.eqRefl _)
      (polar_germ_cap_point qzero rb qzero r0 Ru Wu Rt Wt c d e F M (qmul μ qzero) he hF far rbnd
        (bound_congr (qmul_zero_right μ).eqSymm (.eqRefl _) (.eqRefl _)
          (GaussianMonicResidualRadius.zero_bounded e (two*F) (by ipra_pos [hF]))))
  let d1 := distance_radius_mono _ _ _ _ ((M*(two*F))*e₀) ((e*e₀)*P) heP hD
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))
    (pole_chart_zero K rb c μ d e F M J he hF hJ hc far.andE₂.andE₂.andE₁ bnd.andE₂.andE₂.andE₁)
  let d2 := distance_radius_mono _ _ _ _ ((M*(two*F₀))*e) ((e*e₀)*P) he₀P hD
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))
    (pole_chart_zero κ r0 c μ d e₀ F₀ M J he₀ hF₀ hJ hc far0 bnd.andE₂.andE₂.andE₂)
  let t3 : Γ ⊢[PRAAx] bounded (qmul u (qsub (polarModel qzero rb qzero r0 Ru Wu Rt Wt c) ρ))
      (F₀*polarRadius Ru Rt F M) ((e*e₀)*P) :=
    bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
      (bounded_product u _ F₀ e₀ _ (e*P) he₀ heP (inverse_bound _ e₀ F₀ he₀ hF₀ far0)
        (polar_chart_zero qzero rb qzero r0 Ru Wu Rt Wt c μ d e F M J he hF hJ hc far rbnd))
  let t4 : Γ ⊢[PRAAx] bounded
      (qmul (qsub (qmul qone u) (evaluate (poleChart qone r0 c μ d) qzero)) ρ)
      ((one*(two*F₀))*polarCap Ru Rt F M) ((e*e₀)*P) :=
    bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
      (bounded_product _ ρ _ (e₀*P) _ e he₀P he
        (pole_chart_zero qone r0 c μ d e₀ F₀ one J he₀ hF₀ hJ hc far0 qone_bounded) hρ)
  distance_congr
    (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl u) (reduced_model_eq rb r0 Ru Wu Rt Wt c)))
    ((zero_free_chart_evaluation K rb κ r0 Ru Wu Rt Wt c μ d qzero).eqTrans
      (qadd_congr (.eqRefl _)
        (truncated_product_zero _ _ d d d (pole_chart_length qone r0 c μ d)
          (polar_chart_length _ _ _ _ _ _ _ _ _ _ _)))).eqSymm
    (.eqRefl _) (.eqRefl _)
    (bound_congr (centre_identity _ _ _ _ u _ ρ _) (.eqRefl _) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ hD
        (bounded_sum_same _ _ _ _ _ hD (bounded_sum_same _ _ _ _ _ hD d1 d2) t3) t4))

#print axioms product_cap_uniform
#print axioms zero_free_radius_cap
#print axioms zero_free_overlap
#print axioms zero_free_chart_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelChart
