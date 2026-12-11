import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ExplicitPartCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaLists

/-!
# A bound of the model without partial fractions at `s = 0` at a point, free of root counts

Notation of `ZeroFreeModelAlgebra`: in the chart coordinate `z` (the point `s = 0` at `r0`, the point
`s = 1` at `r1 = chartOne r0`, the point `β` at `rb`),

  `zeroFreeModel K rb κ r0 Ru Wu Rt Wt z
      = K/(z − rb) + κ/(z − r0) + (1/(z − r0))·(Σ_t Wt_i/(z − Rt_i) + Σ_u Wu_i/(z − Ru_i))`,

and by `ZeroFreeModelAlgebra.zero_free_split`, with the reduced weights and `κ = G(1)`,

  `zeroFreeModel(z) = C(z − r0) − c(z − r0)·(Σ_u(z) − Σ_t(z))`,

`C = ReferenceModelAlgebra.regular K (rb − r0) κ f`, `c = ReferenceModelAlgebra.factor f`,
`Σ_u(z) = rootSum Ru (length Ru) z`, `Σ_t(z) = rootSum Rt (length Rt) z`.

The term-by-term caps of the charts of the model (`PoleSumChart.polarCap`, `polarRadius`) contain
the lengths of the two root lists. The bound of this module does not: the two root sums enter as
two VALUES with their own bounds `Un/Ud`, `Tn/Td` (for the untwisted list a bound from a margin of
the product of the tables, `WindowTwoSidedMargin.untwisted_bound_of_margin`; for the twisted list
`TwistAuditTransfer.twisted_sum_uniform`), and the explicit part is bounded from the three
separations of the point from `r0`, `r1`, `rb`.

## The explicit part at a complex point

`ExplicitPartCentre.centre_regular_bounded` and `ExplicitPartCentre.centre_weight_upper` bound
`regular K (rb − r0) κ f (z − r0)` and `factor f (z − r0)` from

    `far0 : lower (z − r0) e₀ F₀`,   `far1 : lower (z − chartOne r0) e₁ F₁`,   `farb : lower (z − rb) e_b F_b`

with no hypothesis on the position of `z`: the point need not be real. They are used here as they
are; nothing had to be added for complex points.

## Results (arbitrary terms, arbitrary context)

* `split_value_bounded`: `|C − k·(Su − St)| ≤ Cn/Cd + (kn/kd)·(Un/Ud + Tn/Td)` (`splitNum/splitDen`);
* `zero_free_point_bounded`: **the pointwise bound of the model**,

      `|zeroFreeModel K rb κ r0 Ru Wu Rt Wt z| ≤ pointNum/pointDen
          = Kn·F_b/(Kd·e_b) + fv·F₀·F₁/(fl·e₀·e₁) + kn·F₁/(kd·e₁)
              + (fv·F₀·F₁/(fl·e₀·e₁))·(Un/Ud + Tn/Td)`;

* `point_den_positive`: `1 ≤ pointDen`.

The constants: `|K| ≤ Kn/Kd`, `|κ| ≤ kn/kd`, `|f| ≥ fl/fv`, the three separations of `z`, and the
two bounds of the root sums at `z`. **No list length occurs in `pointNum`, `pointDen`.** The
separation `e/F` of the roots from `z` and from `r1` does not occur in them either: it is used only
for the reciprocal identities of `zero_free_split` (with the weakened constants `1/(F·F₁)`).

Not proved here (explicit hypotheses): `κ ≐ logMean f Σ_u(r1) Σ_t(r1)` (`hκ`), the reduced weights
(`hWu`, `hWt`), the separations `e/F` of every root from `z` and from `r1`, the three separations of
`z`, the bounds of `K`, `κ`, the lower bound of `f`, the two bounds of the root sums at `z`, and
`1 ≤ ·` for the denominators.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapPoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub qnegative bounded)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product bounded_difference)
open GaussianRationalLowerBounds (lower)
open JoinNoGoOrder (lower_mono)
open GaussianRationalRootLogDerivative (rootSum)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean regular factor)
open ZeroFreeModelAlgebra (zeroFreeModel reducedFrom zero_free_split)
open ExplicitPartRegular (regularNum regularDen regular_den_positive)
open ExplicitPartCentre (centre_regular_bounded centre_weight_upper)
open VerticalSchemaLists (apart_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### A regular part minus a factor times a difference of two values -/

/-- The numerator of `Cn/Cd + (kn/kd)·(Un/Ud + Tn/Td)` over `splitDen`. -/
abbrev splitNum (Cn Cd kn kd Un Ud Tn Td : PTm n) : PTm n :=
  Cn*(kd*(Ud*Td))+(kn*(Un*Td+Tn*Ud))*Cd

/-- The common denominator `Cd·(kd·(Ud·Td))`. -/
abbrev splitDen (Cd kd Ud Td : PTm n) : PTm n := Cd*(kd*(Ud*Td))

/-- **`|C − k·(Su − St)| ≤ Cn/Cd + (kn/kd)·(Un/Ud + Tn/Td)`.** -/
theorem split_value_bounded (C k Su St Cn Cd kn kd Un Ud Tn Td : PTm n)
    (hCd : Γ ⊢[PRAAx] le one Cd) (hkd : Γ ⊢[PRAAx] le one kd)
    (hUd : Γ ⊢[PRAAx] le one Ud) (hTd : Γ ⊢[PRAAx] le one Td)
    (hC : Γ ⊢[PRAAx] bounded C Cn Cd) (hk : Γ ⊢[PRAAx] bounded k kn kd)
    (hU : Γ ⊢[PRAAx] bounded Su Un Ud) (hT : Γ ⊢[PRAAx] bounded St Tn Td) :
    Γ ⊢[PRAAx] bounded (qsub C (qmul k (qsub Su St))) (splitNum Cn Cd kn kd Un Ud Tn Td)
      (splitDen Cd kd Ud Td) :=
  bounded_difference _ _ _ _ _ _ hCd (by ipra_pos) hC
    (bounded_product _ _ _ _ _ _ hkd (by ipra_pos) hk
      (bounded_difference _ _ _ _ _ _ hUd hTd hU hT))

/-! ### The model at a point -/

/-- The numerator of the bound of the model at a point: no list length occurs. -/
abbrev pointNum (Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td : PTm n) : PTm n :=
  splitNum (regularNum Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb) (regularDen Kd kd fl e0 e1 eb)
    (fv*(F0*F1)) (fl*(e0*e1)) Un Ud Tn Td

/-- The denominator of the bound of the model at a point: no list length occurs. -/
abbrev pointDen (Kd kd fl e0 e1 eb Ud Td : PTm n) : PTm n :=
  splitDen (regularDen Kd kd fl e0 e1 eb) (fl*(e0*e1)) Ud Td

theorem point_den_positive (Kd kd fl e0 e1 eb Ud Td : PTm n) (hKd : Γ ⊢[PRAAx] le one Kd)
    (hkd : Γ ⊢[PRAAx] le one kd) (hfl : Γ ⊢[PRAAx] le one fl) (he0 : Γ ⊢[PRAAx] le one e0)
    (he1 : Γ ⊢[PRAAx] le one e1) (heb : Γ ⊢[PRAAx] le one eb) (hUd : Γ ⊢[PRAAx] le one Ud)
    (hTd : Γ ⊢[PRAAx] le one Td) : Γ ⊢[PRAAx] le one (pointDen Kd kd fl e0 e1 eb Ud Td) :=
  Common.one_le_mul _ _ (regular_den_positive Kd kd fl e0 e1 eb hKd hkd hfl he0 he1 heb)
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hfl (Common.one_le_mul _ _ he0 he1))
      (Common.one_le_mul _ _ hUd hTd))

/-- **The model without partial fractions at `s = 0`, bounded at a point by constants that contain
no list length.** With `|K| ≤ Kn/Kd`, `|κ| ≤ kn/kd`, `|f| ≥ fl/fv`, the separations
`|z − r0| ≥ e₀/F₀`, `|z − r1| ≥ e₁/F₁`, `|z − rb| ≥ e_b/F_b` and the bounds `|Σ_u(z)| ≤ Un/Ud`,
`|Σ_t(z)| ≤ Tn/Td` of the two root sums at `z`:

  `|zeroFreeModel(z)| ≤ Kn·F_b/(Kd·e_b) + fv·F₀·F₁/(fl·e₀·e₁) + kn·F₁/(kd·e₁)
      + (fv·F₀·F₁/(fl·e₀·e₁))·(Un/Ud + Tn/Td)`.

The separation `e/F` of the roots from `z` and from `r1` is not in the bound. -/
theorem zero_free_point_bounded
    (K rb κ f r0 Ru Wu Rt Wt z e F Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td : PTm n)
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
    (farU : Γ ⊢[PRAAx] factorsApart Ru z e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT : Γ ⊢[PRAAx] factorsApart Rt z e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (lf : Γ ⊢[PRAAx] lower f fl fv)
    (far0 : Γ ⊢[PRAAx] lower (qsub z r0) e0 F0)
    (far1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r0)) e1 F1)
    (farb : Γ ⊢[PRAAx] lower (qsub z rb) eb Fb)
    (hK : Γ ⊢[PRAAx] bounded K Kn Kd) (hκb : Γ ⊢[PRAAx] bounded κ kn kd)
    (hU : Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) z) Un Ud)
    (hT : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) z) Tn Td) :
    Γ ⊢[PRAAx] bounded (zeroFreeModel K rb κ r0 Ru Wu Rt Wt z)
      (pointNum Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb Un Ud Tn Td)
      (pointDen Kd kd fl e0 e1 eb Ud Td) :=
  have hFF : Γ ⊢[PRAAx] le one (F*F1) := Common.one_le_mul _ _ hF hF1
  have wk : Γ ⊢[PRAAx] le (one*F) (e*(F*F1)) := by ipra_le! with [he, hF1]
  have wk1 : Γ ⊢[PRAAx] le (one*F1) (e1*(F*F1)) := by ipra_le! with [he1, hF]
  bound_congr
    (zero_free_split K rb κ f r0 Ru Wu Rt Wt z one (F*F1) e0 F0 (le_refl one) hFF he0 hF0 hκ hWu hWt
      (apart_mono Ru z e F one (F*F1) hF hFF wk farU)
      (apart_mono Ru (chartOne r0) e F one (F*F1) hF hFF wk farU1)
      (apart_mono Rt z e F one (F*F1) hF hFF wk farT)
      (apart_mono Rt (chartOne r0) e F one (F*F1) hF hFF wk farT1) far0
      (lower_mono _ e1 F1 one (F*F1) hF1 hFF far1 wk1)).eqSymm
    (.eqRefl _) (.eqRefl _)
    (split_value_bounded _ _ _ _ _ _ _ _ Un Ud Tn Td
      (regular_den_positive Kd kd fl e0 e1 eb hKd hkd hfl he0 he1 heb) (by ipra_pos) hUd hTd
      (centre_regular_bounded K rb κ f r0 z Kn Kd kn kd fl fv e0 F0 e1 F1 eb Fb hKd hkd hfl hfv
        he0 hF0 he1 hF1 heb hFb lf far0 far1 farb hK hκb)
      (centre_weight_upper f r0 z fl fv e0 F0 e1 F1 hfl hfv he0 hF0 he1 hF1 lf far0 far1) hU hT)

#print axioms split_value_bounded
#print axioms point_den_positive
#print axioms zero_free_point_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapPoint
