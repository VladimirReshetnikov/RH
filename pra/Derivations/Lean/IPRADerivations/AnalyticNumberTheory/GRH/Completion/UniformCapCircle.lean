import IPRADerivations.AnalyticNumberTheory.GRH.Completion.UniformCapPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.UniformCapChart

/-!
# The model bounded on a circle of a chart, from the data of the points of the circle

`UniformCapChart.modelCircle K rb κ r0 Ru Wu Rt Wt c μ r Bn Bd` (the model is at most `Bn/Bd` on the
circle `|ζ| = r` of the chart with the centre `c` and the step vector `μ`) is the hypothesis of the
caps of `UniformCapChart`. Here it is derived from `UniformCapPoint.zero_free_point_bounded` at
every point of the circle.

## The data of the circle

`circleData rb r0 Ru Rt c μ r e F e₀ F₀ e₁ F₁ e_b F_b Un Ud Tn Td`: for every `z` with `|z|² = 1`,
at the point `Z = c + μ·(r·z)`,

* every entry of `Ru` and of `Rt` is at distance at least `e/F` from `Z`;
* `|Z − r0| ≥ e₀/F₀`, `|Z − chartOne r0| ≥ e₁/F₁`, `|Z − rb| ≥ e_b/F_b`;
* `|rootSum Ru (length Ru) Z| ≤ Un/Ud` and `|rootSum Rt (length Rt) Z| ≤ Tn/Td`.

It is one universally quantified formula over the Gaussian rational points of the unit circle (the
form that `PrimeRemainderCauchyScaledCircle.evaluatedCircle` has), not a schema over mesh points.

## Results (arbitrary terms, arbitrary context)

* `circle_data_at`: the data at one point of the circle;
* `model_circle_of_data`: **`circleData` gives
  `modelCircle K rb κ r0 Ru Wu Rt Wt c μ r pointNum pointDen`**, with the constants of
  `UniformCapPoint` (no list length; the separation `e/F` of the roots does not occur in them);
* `zero_free_long_circle_of_data`: the long chart on the circle, in the format of the finite Cauchy
  estimate, with any `A ≥ pointNum/pointDen + 1`;
* `zero_free_prefix_cap_of_data`: **every low prefix of the long chart is at most `4·A` on
  `|ζ| ≤ r/2`**, `A ≥ pointNum/pointDen + 1`.

Not proved here (named hypotheses): `circleData` itself (the separations and the two bounds of the
root sums at every point of the circle: for the untwisted list the supplier at a point is
`WindowTwoSidedMargin.untwisted_bound_of_margin` from a margin of the product of the tables at that
point, for the twisted list `TwistAuditTransfer.twisted_sum_uniform`; neither is applied here),
`κ ≐ logMean f Σ_u(r1) Σ_t(r1)`, the reduced weights, the separations of the roots from `r1`, the
bounds of `K`, `κ`, the lower bound of `f`, positivity of the denominators, and in the two last
statements the hypotheses of `UniformCapChart.zero_free_long_circle`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapCircle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (qsub qnegative bounded subst_bounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower subst_lower)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open TubeMarksNodes (factorsApart subst_factorsApart)
open WeightedContourTables (chartOne subst_chartOne)
open ReferenceModelAlgebra (logMean subst_logMean)
open PrimeRemainderCauchyScaledCircle (unitCircle subst_unitCircle evaluatedCircle)
open AnchorGermTruncation (truncatedTable)
open PoleSumChart (polarApart)
open ZeroFreeModelAlgebra (zeroFreeModel subst_zeroFreeModel reducedFrom subst_reducedFrom)
open ZeroFreeModelChart (zeroFreeBounds zeroFreeChart)
open UniformCapPoint (pointNum pointDen point_den_positive zero_free_point_bounded)
open UniformCapChart (modelCircle chartErrNum zero_free_long_circle zero_free_prefix_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The point `c + μ·(r·z)` of the chart circle. -/
abbrev circlePoint (c μ r z : PTm n) : PTm n := qadd c (qmul μ (qmul (radiusPoint r one) z))

/-- The separations and the two bounds of the root sums at every point `c + μ·(r·z)`, `|z|² = 1`,
of the circle. -/
def circleData (rb r0 Ru Rt c μ r e F e0 F0 e1 F1 eb Fb Un Ud Tn Td : PTm n) : Fm PTm n := .all
  (unitCircle (var 0) ⟶
    (factorsApart (Syn.shift Ru) (circlePoint (Syn.shift c) (Syn.shift μ) (Syn.shift r) (var 0))
        (Syn.shift e) (Syn.shift F) ⋏
      factorsApart (Syn.shift Rt) (circlePoint (Syn.shift c) (Syn.shift μ) (Syn.shift r) (var 0))
        (Syn.shift e) (Syn.shift F) ⋏
      lower (qsub (circlePoint (Syn.shift c) (Syn.shift μ) (Syn.shift r) (var 0)) (Syn.shift r0))
        (Syn.shift e0) (Syn.shift F0) ⋏
      lower (qsub (circlePoint (Syn.shift c) (Syn.shift μ) (Syn.shift r) (var 0))
        (chartOne (Syn.shift r0))) (Syn.shift e1) (Syn.shift F1) ⋏
      lower (qsub (circlePoint (Syn.shift c) (Syn.shift μ) (Syn.shift r) (var 0)) (Syn.shift rb))
        (Syn.shift eb) (Syn.shift Fb) ⋏
      bounded (rootSum (Syn.shift Ru) (length (Syn.shift Ru))
        (circlePoint (Syn.shift c) (Syn.shift μ) (Syn.shift r) (var 0))) (Syn.shift Un) (Syn.shift Ud) ⋏
      bounded (rootSum (Syn.shift Rt) (length (Syn.shift Rt))
        (circlePoint (Syn.shift c) (Syn.shift μ) (Syn.shift r) (var 0))) (Syn.shift Tn) (Syn.shift Td)))

ipra_subst circleData [Syn.shift_subst, Syn.subst_shift]

/-- The data at one point of the circle. -/
theorem circle_data_at (rb r0 Ru Rt c μ r e F e0 F0 e1 F1 eb Fb Un Ud Tn Td z : PTm n)
    (h : Γ ⊢[PRAAx] circleData rb r0 Ru Rt c μ r e F e0 F0 e1 F1 eb Fb Un Ud Tn Td)
    (hz : Γ ⊢[PRAAx] unitCircle z) :
    Γ ⊢[PRAAx] factorsApart Ru (circlePoint c μ r z) e F ⋏
      factorsApart Rt (circlePoint c μ r z) e F ⋏
      lower (qsub (circlePoint c μ r z) r0) e0 F0 ⋏
      lower (qsub (circlePoint c μ r z) (chartOne r0)) e1 F1 ⋏
      lower (qsub (circlePoint c μ r z) rb) eb Fb ⋏
      bounded (rootSum Ru (length Ru) (circlePoint c μ r z)) Un Ud ⋏
      bounded (rootSum Rt (length Rt) (circlePoint c μ r z)) Tn Td := by
  ipra_elim h at z with [hz] using [circleData]

/-- **The model is bounded on the circle by constants that contain no list length**, from the data
of the points of the circle. -/
theorem model_circle_of_data
    (K rb κ f r0 Ru Wu Rt Wt c μ r e F Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (heb : Γ ⊢[PRAAx] le one eb) (hFb : Γ ⊢[PRAAx] le one Fb)
    (hUd : Γ ⊢[PRAAx] le one Ud) (hTd : Γ ⊢[PRAAx] le one Td)
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
    (data : Γ ⊢[PRAAx] circleData rb r0 Ru Rt c μ r e F e0 F0 e1 F1 eb Fb Un Ud Tn Td) :
    Γ ⊢[PRAAx] modelCircle K rb κ r0 Ru Wu Rt Wt c μ r
      (pointNum Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td)
      (pointDen Kd kd fl e0 e1 eb Ud Td) := by
  unfold modelCircle
  ipra_enter [hz] with [he, hF, hKd, hkd, hfl, hfv, he0, hF0, he1, hF1, heb, hFb, hUd, hTd, hκ, hWu,
    hWt, farU1, farT1, lf, hK, hκb, data] using [subst_bounded, subst_unitCircle, subst_radiusPoint,
    subst_zeroFreeModel, subst_logMean, subst_rootSum, subst_length, subst_chartOne,
    subst_reducedFrom, subst_factorsApart, subst_lower, subst_circleData]
  have h := circle_data_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) data hz
  exact zero_free_point_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he hF hKd
    hkd hfl hfv he0 hF0 he1 hF1 heb hFb hUd hTd hκ hWu hWt h.andE₁ farU1 h.andE₂.andE₁ farT1 lf
    h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₁ hK hκb
    h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

/-- **The long chart on the circle, from the data of the points of the circle.** The lengths of
the root lists occur in the guard only. -/
theorem zero_free_long_circle_of_data
    (K rb κ f r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r A : PTm n)
    (Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (heb : Γ ⊢[PRAAx] le one eb) (hFb : Γ ⊢[PRAAx] le one Fb)
    (hUd : Γ ⊢[PRAAx] le one Ud) (hTd : Γ ⊢[PRAAx] le one Td)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M) ((e*e₀)*unit (succ D)))
    (hA : Γ ⊢[PRAAx] le (pointNum Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td+
        pointDen Kd kd fl e0 e1 eb Ud Td) (A*pointDen Kd kd fl e0 e1 eb Ud Td))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
    (data : Γ ⊢[PRAAx] circleData rb r0 Ru Rt c μ r e F e0 F0 e1 F1 eb Fb Un Ud Tn Td) :
    Γ ⊢[PRAAx] evaluatedCircle (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) (radiusPoint r one) A
      one :=
  zero_free_long_circle K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M U V r _ _ A he hF he₀ hF₀ hV hr
    (point_den_positive Kd kd fl e0 e1 eb Ud Td hKd hkd hfl he0 he1 heb hUd hTd) far far0 bnd hμ
    reach reach₀ guard hA
    (model_circle_of_data K rb κ f r0 Ru Wu Rt Wt c μ r e F Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un
      Ud Tn Td he hF hKd hkd hfl hfv he0 hF0 he1 hF1 heb hFb hUd hTd hκ hWu hWt farU1 farT1 lf hK
      hκb data)

/-- **Every low prefix of the long chart is at most `4·A` on `|ζ| ≤ r/2`**, `A ≥ pointNum/pointDen
+ 1`: a cap of a chart of the model that contains no list length. -/
theorem zero_free_prefix_cap_of_data
    (K rb κ f r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r A w : PTm n)
    (Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hV : Γ ⊢[PRAAx] le one V)
    (hr : Γ ⊢[PRAAx] le one r) (hd : Γ ⊢[PRAAx] le d D)
    (hKd : Γ ⊢[PRAAx] le one Kd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hfl : Γ ⊢[PRAAx] le one fl) (hfv : Γ ⊢[PRAAx] le one fv)
    (he0 : Γ ⊢[PRAAx] le one e0) (hF0 : Γ ⊢[PRAAx] le one F0)
    (he1 : Γ ⊢[PRAAx] le one e1) (hF1 : Γ ⊢[PRAAx] le one F1)
    (heb : Γ ⊢[PRAAx] le one eb) (hFb : Γ ⊢[PRAAx] le one Fb)
    (hUd : Γ ⊢[PRAAx] le one Ud) (hTd : Γ ⊢[PRAAx] le one Td)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*(two*r)*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*(two*r)*(two*F₀)) (e₀*(V*one)))
    (guard : Γ ⊢[PRAAx] le (chartErrNum Ru Rt D e F e₀ F₀ M) ((e*e₀)*unit (succ D)))
    (hA : Γ ⊢[PRAAx] le (pointNum Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td+
        pointDen Kd kd fl e0 e1 eb Ud Td) (A*pointDen Kd kd fl e0 e1 eb Ud Td))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
    (data : Γ ⊢[PRAAx] circleData rb r0 Ru Rt c μ r e F e0 F0 e1 F1 eb Fb Un Ud Tn Td)
    (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] bounded
      (evaluate (truncatedTable (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) D d)
        (qmul (radiusPoint r one) w)) (A*succ one+A*succ one) one :=
  zero_free_prefix_cap K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r _ _ A w he hF he₀ hF₀ hV hr
    (point_den_positive Kd kd fl e0 e1 eb Ud Td hKd hkd hfl he0 he1 heb hUd hTd) hd far far0 bnd hμ
    reach reach₀ guard hA
    (model_circle_of_data K rb κ f r0 Ru Wu Rt Wt c μ r e F Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un
      Ud Tn Td he hF hKd hkd hfl hfv he0 hF0 he1 hF1 heb hFb hUd hTd hκ hWu hWt farU1 farT1 lf hK
      hκb data) hw

#print axioms circle_data_at
#print axioms model_circle_of_data
#print axioms zero_free_long_circle_of_data
#print axioms zero_free_prefix_cap_of_data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapCircle
