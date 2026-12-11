import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.UniformCapCauchy

/-!
# A cap of the charts of the model without partial fractions at `s = 0` that reads no root count

Notation of `ZeroFreeModelChart`: `zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d` is the chart of the
degree `d` of `zeroFreeModel K rb κ r0 Ru Wu Rt Wt` about the centre `c`, in the chart variable `ζ`
with `z = c + μ·ζ`. Its caps in the tree (`ZeroFreeModelChart.zero_free_radius_cap`) are sums of the
caps of its terms and contain `PoleSumChart.polarCap Ru Rt F M = (N_t + N_u + 2)·M·3F`: the lengths
of the two root lists and the bound `M` of the weights.

Here the cap is taken from a bound of the MODEL on a circle (`UniformCapPoint.zero_free_point_bounded`
supplies such a bound at a point, with constants that contain no list length), through one long
chart:

1. the long chart `P = zeroFreeChart … c μ D` is within `chartErrNum/(e·e₀·2^(D+1))` of the model at
   every point of `|ζ| ≤ r` (`zero_free_chart_error`); the numerator contains `polarRadius`,
   `polarCap` (the root counts) and `D` linearly, the denominator `2^(D+1)`;
2. if the model is at most `Bn/Bd` on the circle `|ζ| = r` and
   `chartErrNum ≤ e·e₀·2^(D+1)` (**a lower bound on `D`, the only hypothesis that reads the root
   counts**), then `|P(ζ)| ≤ A` on that circle for every `A ≥ Bn/Bd + 1` (`zero_free_long_circle`);
3. by the finite Cauchy estimate (`UniformCapCauchy`), on `|ζ| ≤ r/2` every low prefix
   `T_d P = truncatedTable P D d`, `d ≤ D`, is at most `4·A`, and `|P − T_d P| ≤ 2·A/2^(d+1)`
   (`zero_free_prefix_cap`, `zero_free_prefix_tail`), and `T_d P` is within
   `(2·A + 1)/2^(d+1)` of the model if `chartErrNum·2^(d+1) ≤ e·e₀·2^(D+1)`
   (`zero_free_prefix_error`).

## The form of the hypothesis on the model

The Cauchy lemmas of the tree consume `PrimeRemainderCauchyScaledCircle.evaluatedCircle`, a
universally quantified formula over the Gaussian rational points of the unit circle. The hypothesis
on the model is therefore the formula

  `modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd`:
      for every `z` with `|z|² = 1`:  `|zeroFreeModel(c + μ·(r·z))| ≤ Bn/Bd`

(`r` a natural number, the radius of the circle in the chart variable): a universally quantified
hypothesis, not a schema over mesh points of the circle. `model_circle_at` reads it at a point.

## Results

* `zero_free_chart_error` (arbitrary terms): for `|ζ| ≤ r`, `1 ≤ r`, the separations of the centre,
  `(U/V)·2r ≤ e/(2F)`, `(U/V)·2r ≤ e₀/(2F₀)`:

      `|zeroFreeModel(c + μ·ζ) − zeroFreeChart_d(ζ)| ≤ chartErrNum/(e·e₀·2^(d+1))`,
      `chartErrNum = M·2F·e₀ + M·2F₀·e + 3F₀·A·e₀ + 2F₀·C·e + 2F₀·A + d·3F₀·C·e·e₀`

  (`A = polarRadius Ru Rt F M`, `C = polarCap Ru Rt F M`);
* `zero_free_long_cap_point`: at such a point, a bound `Bn/Bd` of the model, the guard
  `chartErrNum ≤ e·e₀·2^(D+1)` and `Bn + Bd ≤ A·Bd` give `|zeroFreeChart_D(ζ)| ≤ A`;
* `zero_free_long_circle`: **`evaluatedCircle (zeroFreeChart … c μ D) (radiusPoint r 1) A 1`** from
  `modelCircle`;
* `zero_free_prefix_cap`, `zero_free_prefix_tail`, `zero_free_prefix_close`,
  `zero_free_prefix_error`: the consequences on `|ζ| ≤ r/2` (`ζ = r·w`, `|w| ≤ 1/2`) for the low
  prefixes of the long chart.

## Where list lengths occur

In `chartErrNum` only, hence only in the two guards `chartErrNum ≤ e·e₀·2^(D+1)` and
`chartErrNum·2^(d+1) ≤ e·e₀·2^(D+1)`: lower bounds on the degree `D` of the auxiliary long chart.
The caps `A`, `2·A`, `4·A` and the errors `2·A/2^(d+1)`, `(2·A+1)/2^(d+1)` contain none (given a
bound `Bn/Bd` of the model that contains none). `M` (the bound of the weights) also occurs in
`chartErrNum` only.

Not proved here (named hypotheses): `1 ≤ e, F, e₀, F₀, V, r, Bd`, the separations `far`, `far0` of
the centre, `bnd : zeroFreeBounds`, `|μ| ≤ U/V`, the two reaches, `modelCircle`, the guards,
`Bn + Bd ≤ A·Bd`, `d ≤ D`. **Not proved here: that the low prefix `truncatedTable (zeroFreeChart …
c μ D) D d` IS `zeroFreeChart … c μ d`** (prefix compatibility of the charts); the statements below
are about the low prefix of the long chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono
  bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (evaluate positive_product qadd qmul qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (reciprocal qone qone_bounded bound_congr bounded_product
  bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open FinitePolePilotChain (diskCap disk_cap_at)
open PrimeRemainderCauchyScaledCircle (unitCircle subst_unitCircle evaluatedCircle
  subst_evaluatedCircle)
open AnchorGermTruncation (truncatedTable)
open AnchorGermProduct (truncatedProduct product_tail)
open PoleSumAlgebra (polarModel)
open PoleSumChart (polarApart polarRadius polarCap polarChart polar_chart_length polar_chart_error
  subst_polarApart)
open PoleSumStage (polar_radius_cap)
open ZeroFreeModelPole (poleChart pole_chart_length pole_chart_error pole_radius_cap)
open ZeroFreeModelAlgebra (zeroFreeModel subst_zeroFreeModel)
open ZeroFreeModelChart (zeroFreeBounds subst_zeroFreeBounds zeroFreeChart subst_zeroFreeChart
  zero_free_chart_length zero_free_chart_evaluation reduced_bounds reduced_model_eq)
open UniformCapCauchy (circle_half_cap circle_half_tail circle_half_close circle_half_prefix_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The error of a chart at a point of its disk -/

/-- The numerator of the error of the chart of the degree `d` on `|ζ| ≤ r`, over `e·e₀·2^(d+1)`:
`M·2F·e₀ + M·2F₀·e + 3F₀·A·e₀ + 2F₀·C·e + 2F₀·A + d·3F₀·C·e·e₀`, `A = polarRadius`, `C = polarCap`.
The lengths of the root lists occur here and nowhere else in this module. -/
abbrev chartErrNum (Ru Rt d e F e₀ F₀ M : PTm n) : PTm n :=
  (((((M*(two*F))*e₀+(M*(two*F₀))*e)+((one*(num 3*F₀))*polarRadius Ru Rt F M)*e₀)+
      ((one*(two*F₀))*polarCap Ru Rt F M)*e)+(one*(two*F₀))*polarRadius Ru Rt F M)+
    (monus (d+d) d*((one*(num 3*F₀))*polarCap Ru Rt F M))*(e*e₀)

private theorem error_identity (a b a' b' u m ρ p T : PTm n) :
    Γ ⊢[PRAAx]
      qadd (qadd (qadd (qadd (qadd (qsub a a') (qsub b b')) (qmul p (qsub m ρ)))
        (qmul (qsub (qmul qone u) p) ρ)) (qmul (qsub (qmul qone u) p) (qsub m ρ)))
        (qsub (qmul p ρ) T) ≐
      qsub (qadd (qadd a b) (qmul u m)) (qadd (qadd a' b') T) := by
  ipra_gauss_eq

private theorem half_reach (U V e F r : PTm n)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one))) :
    Γ ⊢[PRAAx] le (U*r*(two*F)) (e*(V*one)) :=
  le_trans (le_of_eq_add (d := U*r*(two*F)) (by ipra_ring)) reach

/-- **The chart of the degree `d` against the model at a point of `|ζ| ≤ r`**:
`|zeroFreeModel(c + μ·ζ) − zeroFreeChart_d(ζ)| ≤ chartErrNum/(e·e₀·2^(d+1))`. -/
theorem zero_free_chart_error (K rb κ r0 Ru Wu Rt Wt c μ d e F e₀ F₀ M U V r ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (hζ : Γ ⊢[PRAAx] bounded ζ r one) :
    Γ ⊢[PRAAx] distanceBounded (zeroFreeModel K rb κ r0 Ru Wu Rt Wt (qadd c (qmul μ ζ)))
      (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) ζ)
      (chartErrNum Ru Rt d e F e₀ F₀ M) ((e*e₀)*unit (succ d)) :=
  let P := unit (succ d)
  let hP : Γ ⊢[PRAAx] le one P := unit_positive (succ d)
  let hD : Γ ⊢[PRAAx] le one ((e*e₀)*P) := positive_product _ _ (positive_product _ _ he he₀) hP
  let heP : Γ ⊢[PRAAx] le one (e*P) := positive_product _ _ he hP
  let he₀P : Γ ⊢[PRAAx] le one (e₀*P) := positive_product _ _ he₀ hP
  let rbnd := reduced_bounds K κ Ru Wu Rt Wt M bnd
  let z := qadd c (qmul μ ζ)
  let u := reciprocal (qsub z r0)
  let G := poleChart qone r0 c μ d
  let H := polarChart qzero rb qzero r0 Ru Wu Rt Wt c μ d
  let p := evaluate G ζ
  let m := polarModel qzero rb qzero r0 Ru Wu Rt Wt z
  let ρ := evaluate H ζ
  let A := polarRadius Ru Rt F M
  let C := polarCap Ru Rt F M
  let rE := half_reach U V e F r reach
  let rE₀ := half_reach U V e₀ F₀ r reach₀
  let hζ2 : Γ ⊢[PRAAx] bounded ζ (two*r) one :=
    bounded_radius_mono_one (le_of_eq_add (d := r) (by ipra_ring)) hζ
  let capG : Γ ⊢[PRAAx] diskCap G (two*r) one (one*(num 3*F₀)) one :=
    pole_radius_cap qone r0 c μ d e₀ F₀ one U V (two*r) _ he₀ hF₀ hV far0 qone_bounded hμ reach₀
      (le_refl _)
  let capH : Γ ⊢[PRAAx] diskCap H (two*r) one C one :=
    polar_radius_cap qzero rb qzero r0 Ru Wu Rt Wt c μ d e F M U V (two*r) C he hF hV far rbnd hμ
      reach (le_refl _)
  let cp : Γ ⊢[PRAAx] bounded p (one*(num 3*F₀)) one := disk_cap_at _ _ _ _ _ ζ capG hζ2
  let cρ : Γ ⊢[PRAAx] bounded ρ C one := disk_cap_at _ _ _ _ _ ζ capH hζ2
  let d1 : Γ ⊢[PRAAx] distanceBounded (qmul K (reciprocal (qsub z rb)))
      (evaluate (poleChart K rb c μ d) ζ) (M*(two*F)) (e*P) :=
    pole_chart_error K rb c μ d e F M two U V r one ζ he hF (le_refl two) hV (le_refl one)
      far.andE₂.andE₂.andE₁ bnd.andE₂.andE₂.andE₁ hμ rE hζ
  let d2 : Γ ⊢[PRAAx] distanceBounded (qmul κ (reciprocal (qsub z r0)))
      (evaluate (poleChart κ r0 c μ d) ζ) (M*(two*F₀)) (e₀*P) :=
    pole_chart_error κ r0 c μ d e₀ F₀ M two U V r one ζ he₀ hF₀ (le_refl two) hV (le_refl one)
      far0 bnd.andE₂.andE₂.andE₂ hμ rE₀ hζ
  let d3 : Γ ⊢[PRAAx] distanceBounded (qmul qone u) p (one*(two*F₀)) (e₀*P) :=
    pole_chart_error qone r0 c μ d e₀ F₀ one two U V r one ζ he₀ hF₀ (le_refl two) hV (le_refl one)
      far0 qone_bounded hμ rE₀ hζ
  let d4 : Γ ⊢[PRAAx] distanceBounded m ρ A (e*P) :=
    polar_chart_error qzero rb qzero r0 Ru Wu Rt Wt c μ d e F M two U V r one ζ he hF (le_refl two)
      hV (le_refl one) far rbnd hμ rE hζ
  let d5 : Γ ⊢[PRAAx] distanceBounded (qmul p ρ) (evaluate (truncatedProduct G H d d d) ζ)
      (monus (d+d) d*((one*(num 3*F₀))*C)) ((one*one)*P) :=
    product_tail G H d d d ζ r (two*r) _ _ one one (pole_chart_length qone r0 c μ d)
      (polar_chart_length _ _ _ _ _ _ _ _ _ _ _) (le_add_right d d) (le_refl one) (le_refl one) hr
      (le_refl _) capG capH hζ
  let t1 := distance_radius_mono _ _ _ _ ((M*(two*F))*e₀) ((e*e₀)*P) heP hD
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) d1
  let t2 := distance_radius_mono _ _ _ _ ((M*(two*F₀))*e) ((e*e₀)*P) he₀P hD
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) d2
  let t3 : Γ ⊢[PRAAx] bounded (qmul p (qsub m ρ)) (((one*(num 3*F₀))*A)*e₀) ((e*e₀)*P) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) heP) hD
      (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))
      (bounded_product p (qsub m ρ) _ one _ (e*P) (le_refl one) heP cp d4)
  let t4 : Γ ⊢[PRAAx] bounded (qmul (qsub (qmul qone u) p) ρ) (((one*(two*F₀))*C)*e) ((e*e₀)*P) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ he₀P (le_refl one)) hD
      (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))
      (bounded_product _ ρ _ (e₀*P) _ one he₀P (le_refl one) d3 cρ)
  let t5 : Γ ⊢[PRAAx] bounded (qmul (qsub (qmul qone u) p) (qsub m ρ)) ((one*(two*F₀))*A)
      ((e*e₀)*P) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ he₀P heP) hD
      (mul_le_mul_left ((one*(two*F₀))*A)
        (le_congr (Common.mul_one_right _) (by ipra_ring) (mul_le_mul_left ((e*e₀)*P) hP)))
      (bounded_product _ (qsub m ρ) _ (e₀*P) _ (e*P) he₀P heP d3 d4)
  let t6 := distance_radius_mono _ _ _ _ ((monus (d+d) d*((one*(num 3*F₀))*C))*(e*e₀)) ((e*e₀)*P)
    (positive_product _ _ (positive_product _ _ (le_refl one) (le_refl one)) hP) hD
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) d5
  distance_congr
    (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl u) (reduced_model_eq rb r0 Ru Wu Rt Wt z)))
    (zero_free_chart_evaluation K rb κ r0 Ru Wu Rt Wt c μ d ζ).eqSymm (.eqRefl _) (.eqRefl _)
    (bound_congr (error_identity _ _ _ _ u m ρ p _) (.eqRefl _) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ hD
        (bounded_sum_same _ _ _ _ _ hD
          (bounded_sum_same _ _ _ _ _ hD
            (bounded_sum_same _ _ _ _ _ hD (bounded_sum_same _ _ _ _ _ hD t1 t2) t3) t4) t5) t6))

/-! ### The long chart where the model is bounded -/

/-- **The long chart at a point where the model is bounded.** If `|zeroFreeModel(c + μ·ζ)| ≤ Bn/Bd`
and `chartErrNum ≤ e·e₀·2^(D+1)`, then `|zeroFreeChart_D(ζ)| ≤ A` for every `A ≥ Bn/Bd + 1`. -/
theorem zero_free_long_cap_point
    (K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r Bn Bd A ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hBd : Γ ⊢[PRAAx] le one Bd)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M) ((e*e₀)*unit (succ D)))
    (hA : Γ ⊢[PRAAx] le (Bn+Bd) (A*Bd))
    (hζ : Γ ⊢[PRAAx] bounded ζ r one)
    (model : Γ ⊢[PRAAx] bounded (zeroFreeModel K rb κ r0 Ru Wu Rt Wt (qadd c (qmul μ ζ))) Bn Bd) :
    Γ ⊢[PRAAx] bounded (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) ζ) A one :=
  let hDn : Γ ⊢[PRAAx] le one ((e*e₀)*unit (succ D)) :=
    positive_product _ _ (positive_product _ _ he he₀) (unit_positive _)
  bounded_radius_mono _ (Bd+Bn) Bd A one hBd (le_refl one)
    (le_congr (by ipra_ring) (.eqRefl _) hA)
    (norm_from_distance_same hBd
      (distance_symmetric _ _ _ _ hBd
        (distance_radius_mono _ _ _ _ Bd Bd hDn hBd
          (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left Bd guard))
          (zero_free_chart_error K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r ζ he hF he₀ hF₀ hV
            hr far far0 bnd hμ reach reach₀ hζ)))
      model)

/-- `|r·z| ≤ r` for `|z| = 1`. -/
theorem circle_point (r z : PTm n) (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint r one) z) r one :=
  bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (bounded_product_one_right (le_refl one) (radius_bounded r one (le_refl one))
      (GaussianRationalPowerAlgebra.unit_bounded z hz))

/-- `|r·w| ≤ r` for `|w| ≤ 1/2`. -/
theorem half_point (r w : PTm n) (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint r one) w) r one :=
  bounded_radius_mono _ (r*one) (one*two) r one (by ipra_pos) (le_refl one)
    (le_of_eq_add (d := r) (by ipra_ring))
    (bounded_product _ w r one one two (le_refl one) Common.one_le_two
      (radius_bounded r one (le_refl one)) hw)

/-! ### The model on a circle -/

/-- `|zeroFreeModel(c + μ·(r·z))| ≤ Bn/Bd` for every `z` with `|z|² = 1`: the model is bounded on
the circle of radius `r` of the chart variable. -/
def modelCircle (K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd : PTm n) : Fm PTm n := .all
  (unitCircle (var 0) ⟶
    bounded (zeroFreeModel (Syn.shift K) (Syn.shift rb) (Syn.shift κ) (Syn.shift r0) (Syn.shift Ru)
      (Syn.shift Wu) (Syn.shift Rt) (Syn.shift Wt)
      (qadd (Syn.shift c) (qmul (Syn.shift μ) (qmul (radiusPoint (Syn.shift r) one) (var 0)))))
      (Syn.shift Bn) (Syn.shift Bd))

ipra_subst modelCircle [Syn.shift_subst, Syn.subst_shift]

theorem model_circle_at (K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd z : PTm n)
    (h : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd)
    (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx] bounded
      (zeroFreeModel K rb κ r0 Ru Wu Rt Wt (qadd c (qmul μ (qmul (radiusPoint r one) z)))) Bn Bd := by
  ipra_elim h at z with [hz] using [modelCircle]

/-- **The long chart on the circle where the model is bounded**, in the format of the finite
Cauchy estimate. The guard `chartErrNum ≤ e·e₀·2^(D+1)` is the only hypothesis that reads the
lengths of the root lists: a lower bound on `D`. -/
theorem zero_free_long_circle
    (K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r Bn Bd A : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hBd : Γ ⊢[PRAAx] le one Bd)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M) ((e*e₀)*unit (succ D)))
    (hA : Γ ⊢[PRAAx] le (Bn+Bd) (A*Bd))
    (model : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd) :
    Γ ⊢[PRAAx] evaluatedCircle (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) (radiusPoint r one) A
      one := by
  unfold evaluatedCircle
  ipra_enter [hz] with [he, hF, he₀, hF₀, hV, hr, hBd, far, far0, bnd, hμ, reach, reach₀, guard, hA,
    model] using [subst_bounded, subst_unitCircle, subst_radiusPoint, subst_zeroFreeChart,
    subst_zeroFreeBounds, subst_polarApart, subst_modelCircle, subst_length, subst_unit]
  exact zero_free_long_cap_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (qmul (radiusPoint _ one) (var 0)) he hF he₀ hF₀ hV hr hBd far far0 bnd hμ reach reach₀ guard hA
    (circle_point _ (var 0) hz) (model_circle_at _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) model hz)

/-! ### The low prefixes of the long chart on the half radius -/

/-- **The cap of every low prefix of the long chart on `|ζ| ≤ r/2`: `4·A`.** No list length occurs
in the cap; the degree `d ≤ D` of the prefix is arbitrary. -/
theorem zero_free_prefix_cap
    (K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A w : PTm n)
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
    (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] bounded
      (evaluate (truncatedTable (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) D d)
        (qmul (radiusPoint r one) w)) (A*succ one+A*succ one) one :=
  circle_half_prefix_cap _ D d _ A w (zero_free_chart_length K rb κ r0 Ru Wu Rt Wt c μ D) hd
    (zero_free_long_circle K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r Bn Bd A he hF he₀ hF₀ hV
      hr hBd far far0 bnd hμ reach reach₀ guard hA model) hw

/-- **The tail of a low prefix of the long chart on `|ζ| ≤ r/2`**: `2·A/2^(d+1)`. -/
theorem zero_free_prefix_tail
    (K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A w : PTm n)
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
    (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) (qmul (radiusPoint r one) w))
      (evaluate (truncatedTable (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) D d)
        (qmul (radiusPoint r one) w)) (A*succ one*pw one (succ d)) (pw (succ one) (succ d)) :=
  circle_half_tail _ D d _ A w (zero_free_chart_length K rb κ r0 Ru Wu Rt Wt c μ D) hd
    (zero_free_long_circle K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r Bn Bd A he hF he₀ hF₀ hV
      hr hBd far far0 bnd hμ reach reach₀ guard hA model) hw

/-- **A low prefix of the long chart within `2^-p` of the long chart on `|ζ| ≤ r/2`**, if
`A·2^p ≤ 2^d`. -/
theorem zero_free_prefix_close
    (K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A p w : PTm n)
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
    (pay : Γ ⊢[PRAAx] le (A*unit p) (unit d))
    (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) (qmul (radiusPoint r one) w))
      (evaluate (truncatedTable (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) D d)
        (qmul (radiusPoint r one) w)) one (unit p) :=
  circle_half_close _ D d _ A p w (zero_free_chart_length K rb κ r0 Ru Wu Rt Wt c μ D) hd
    (zero_free_long_circle K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r Bn Bd A he hF he₀ hF₀ hV
      hr hBd far far0 bnd hμ reach reach₀ guard hA model) pay hw

/-- `2·A/2^(d+1)` over the denominator `2^(d+1)`. -/
private theorem tail_unit (A d : PTm n) :
    Γ ⊢[PRAAx] le ((A*succ one*pw one (succ d))*unit (succ d))
      ((A*succ one)*pw (succ one) (succ d)) :=
  le_congr
    ((congrMul ((congrMul (.eqRefl (A*succ one))
        (GaussianPolynomialPerturbation.one_power (succ d))).eqTrans
      (Common.mul_one_right (A*succ one))) (.eqRefl (unit (succ d)))).eqSymm)
    (.eqRefl _) (le_refl ((A*succ one)*unit (succ d)))

/-- **A low prefix of the long chart against the model on `|ζ| ≤ r/2`**:
`|zeroFreeModel(c + μ·ζ) − T_d P(ζ)| ≤ (1 + 2·A)/2^(d+1)`, `ζ = r·w`, `|w| ≤ 1/2`, if
`chartErrNum·2^(d+1) ≤ e·e₀·2^(D+1)`. The root counts occur in this guard only: a lower bound on
the degree `D` of the long chart for the given degree `d` of the prefix. -/
theorem zero_free_prefix_error
    (K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A w : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hBd : Γ ⊢[PRAAx] le one Bd) (hd : Γ ⊢[PRAAx] le d D)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M*unit (succ d))
      ((e*e₀)*unit (succ D)))
    (hA : Γ ⊢[PRAAx] le (Bn+Bd) (A*Bd))
    (model : Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd)
    (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] distanceBounded
      (zeroFreeModel K rb κ r0 Ru Wu Rt Wt (qadd c (qmul μ (qmul (radiusPoint r one) w))))
      (evaluate (truncatedTable (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) D d)
        (qmul (radiusPoint r one) w)) (one+A*succ one) (unit (succ d)) :=
  let hDn : Γ ⊢[PRAAx] le one ((e*e₀)*unit (succ D)) :=
    positive_product _ _ (positive_product _ _ he he₀) (unit_positive _)
  let guard1 : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M) ((e*e₀)*unit (succ D)) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (chartErrNum Ru Rt D e F e₀ F₀ M) (unit_positive (succ d)))) guard
  distance_triangle_same _ _ _ one (A*succ one) (unit (succ d)) (unit_positive (succ d))
    (distance_radius_mono _ _ _ _ one (unit (succ d)) hDn (unit_positive (succ d))
      (le_congr (.eqRefl _) (one_mul _).eqSymm guard)
      (zero_free_chart_error K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r _ he hF he₀ hF₀ hV hr
        far far0 bnd hμ reach reach₀ (half_point r w hw)))
    (distance_radius_mono _ _ _ _ (A*succ one) (unit (succ d)) (unit_positive (succ d))
      (unit_positive (succ d)) (tail_unit A d)
      (zero_free_prefix_tail K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A w he hF he₀
        hF₀ hV hr hBd hd far far0 bnd hμ reach reach₀ guard1 hA model hw))

#print axioms zero_free_chart_error
#print axioms zero_free_long_cap_point
#print axioms zero_free_long_circle
#print axioms zero_free_prefix_cap
#print axioms zero_free_prefix_tail
#print axioms zero_free_prefix_close
#print axioms zero_free_prefix_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapChart
