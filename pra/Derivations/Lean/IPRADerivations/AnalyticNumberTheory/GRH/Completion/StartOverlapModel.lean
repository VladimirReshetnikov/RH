import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumAnchor

/-!
# The model side of the starting overlap at one point

Notation of `PoleSumChart`, `AnchorGermProduct`: `G = polarChart K rb q0 r0 Ru Wu Rt Wt c μ d` is the
Taylor table of degree `d` of the weighted pole sum `polarModel` about the centre `c`, in the chart
variable `ζ` with `z = c + μ·ζ`; `H` is a factor germ of length `d + 1` (for the anchored model the
scaled anchor germ `lam·anchorGerm κ d`); the stage-one germ of the continuation is the truncated
product `truncatedProduct G H d d d`. The starting overlap reads it at `ζ = v/8`, `|v| ≤ 1`.

The links of the model side that exist are joined here, for arbitrary terms in an arbitrary context:

* `inner_point`: `|v| ≤ 1` gives `|v/8| ≤ 1/8`;
* `model_point`: at a point `|w| ≤ 1/8`,

      `|polarModel(c + μ·w)·H(w) − truncatedProduct G H d d d (w)|
          ≤ (Ah·A·2^(d+1) + d·Ag·Ah·(e·J^(d+1))) / ((e·J^(d+1))·2^(d+1))`,

  `A = polarRadius Ru Rt F M`, from `PoleSumChart.polar_chart_error` (the germ of the pole sum
  against the pole sum, error `A/(e·J^(d+1))`) and `AnchorGermProduct.product_tail` (the truncation
  of the product, error `d·Ag·Ah/2^(d+1)`), with the caps `|G| ≤ Ag`, `|H| ≤ Ah` on `|ζ| ≤ R`,
  `2 ≤ R`;
* `model_point_inner`, `model_point_scaled`: the same at `w = v/8`, `|v| ≤ 1`, and at a prescribed
  error `ε₁/D` (guard `payModel`);
* `far_link_of_chart`: a distance from the reference model `chartModel K rb κ f r0 Ru Rt z` (the
  form of `FarRightPrincipalReduced.far_right_point_reduced`) is a distance from
  `polarModel K rb G(r0) r0 Ru Wu Rt Wt z`, by `PoleSumAlgebra.regular_eq_reference`
  (`κ ≐ G(r1)`, the weights of the root lists, the separations).

Not proved here (named hypotheses of `model_point`): `1 ≤ e, F, V`, `2 ≤ J`, the separations
`polarApart` of the centre, the bounds `polarBounds`, `|μ| ≤ U/V`, the reach
`(U/V)·(1/8) ≤ e/(J·F)`, the length of `H`, `2 ≤ R` and the two caps on `|ζ| ≤ R` (suppliers:
`PoleSumStage.polar_radius_cap`, `PoleSumAnchor.anchor_scaled_cap`). Of `far_link_of_chart`: the
hypotheses of `regular_eq_reference`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StartOverlapModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalRootLogDerivative (rootSum)
open WeightedContourTables (chartOne)
open WeightedContourNode (chartModel)
open ReferenceModelAlgebra (logMean)
open TubeMarksNodes (factorsApart)
open FinitePolePilotChain (diskCap disk_cap_at)
open AnchorGermProduct (truncatedProduct product_tail)
open PoleSumAlgebra (polarModel weightsFrom regular_eq_reference)
open PoleSumChart (polarApart polarBounds polarRadius polarChart polar_chart_length polar_chart_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) :=
  le_of_eq_add (d := num 7) (by ipra_ring)

/-- `|v| ≤ 1` gives `|v/8| ≤ 1/8`. -/
theorem inner_point (v : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) v) one (num 8) :=
  bound_congr (.eqRefl _) (Common.mul_one_right one) (.eqRefl _)
    (bounded_product_one_right eight_positive (radius_bounded one (num 8) eight_positive) hv)

/-- **The model side at one point** `|w| ≤ 1/8`: the pole sum times the factor germ against the
truncated product of the germs. -/
theorem model_point (K rb q0 r0 Ru Wu Rt Wt c μ d H e F M J U V R Ag Ah w : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reachJ : Γ ⊢[PRAAx] le (U*one*(J*F)) (e*(V*num 8)))
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capG : Γ ⊢[PRAAx] diskCap (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) R one Ag one)
    (capH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (hw : Γ ⊢[PRAAx] bounded w one (num 8)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (polarModel K rb q0 r0 Ru Wu Rt Wt (qadd c (qmul μ w))) (evaluate H w))
      (evaluate (truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) H d d d) w)
      (Ah*polarRadius Ru Rt F M*((one*one)*unit (succ d))+monus (d+d) d*(Ag*Ah)*(e*pw J (succ d)))
      (e*pw J (succ d)*((one*one)*unit (succ d))) := by
  have hw1 : Γ ⊢[PRAAx] bounded w one one :=
    bounded_radius_mono w one (num 8) one one eight_positive (le_refl one)
      (le_of_eq_add (d := num 7) (by ipra_ring)) hw
  have h12 : Γ ⊢[PRAAx] le (one*one) (two*one : PTm n) := le_of_eq_add (d := one) (by ipra_ring)
  have hwR : Γ ⊢[PRAAx] bounded w R one :=
    bounded_radius_mono w one one R one (le_refl one) (le_refl one)
      (le_congr (.eqRefl _) (Common.mul_one_right R).eqSymm (le_trans h12 hR)) hw1
  have bH : Γ ⊢[PRAAx] bounded (evaluate H w) Ah one := disk_cap_at H R one Ah one w capH hwR
  have hB : Γ ⊢[PRAAx] le one (e*pw J (succ d)) :=
    positive_product _ _ he
      (GaussianPolynomialPerturbation.power_positive J (succ d) (le_trans Common.one_le_two hJ))
  have hD : Γ ⊢[PRAAx] le one ((one*one)*unit (succ d)) :=
    positive_product _ _ (positive_product _ _ (le_refl one) (le_refl one)) (unit_positive (succ d))
  have chart := polar_chart_error K rb q0 r0 Ru Wu Rt Wt c μ d e F M J U V one (num 8) w he hF hJ hV
    eight_positive far bnd hμ reachJ hw
  have left := distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hB bH chart)
  have tail := product_tail (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) H d d d w one R Ag Ah one one
    (polar_chart_length K rb q0 r0 Ru Wu Rt Wt c μ d) hH (le_add_right d d) (le_refl one) (le_refl one)
    (le_refl one) hR capG capH hw1
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hB hD left tail

/-- **The model side at the point `v/8` of the stage-one chart**, `|v| ≤ 1`. -/
theorem model_point_inner (K rb q0 r0 Ru Wu Rt Wt c μ d H e F M J U V R Ag Ah v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reachJ : Γ ⊢[PRAAx] le (U*one*(J*F)) (e*(V*num 8)))
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capG : Γ ⊢[PRAAx] diskCap (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) R one Ag one)
    (capH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (polarModel K rb q0 r0 Ru Wu Rt Wt (qadd c (qmul μ (qmul (radiusPoint one (num 8)) v))))
        (evaluate H (qmul (radiusPoint one (num 8)) v)))
      (evaluate (truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) H d d d)
        (qmul (radiusPoint one (num 8)) v))
      (Ah*polarRadius Ru Rt F M*((one*one)*unit (succ d))+monus (d+d) d*(Ag*Ah)*(e*pw J (succ d)))
      (e*pw J (succ d)*((one*one)*unit (succ d))) :=
  model_point K rb q0 r0 Ru Wu Rt Wt c μ d H e F M J U V R Ag Ah _ he hF hJ hV far bnd hμ reachJ hH hR
    capG capH (inner_point v hv)

/-- **The model side at `v/8` at a prescribed error `ε₁/D`** (`payModel`: the error of
`model_point` is at most `ε₁/D`). -/
theorem model_point_scaled (K rb q0 r0 Ru Wu Rt Wt c μ d H e F M J U V R Ag Ah v ε₁ D : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reachJ : Γ ⊢[PRAAx] le (U*one*(J*F)) (e*(V*num 8)))
    (hH : Γ ⊢[PRAAx] length H ≐ succ d) (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capG : Γ ⊢[PRAAx] diskCap (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) R one Ag one)
    (capH : Γ ⊢[PRAAx] diskCap H R one Ah one)
    (hD : Γ ⊢[PRAAx] le one D)
    (payModel : Γ ⊢[PRAAx] le
      ((Ah*polarRadius Ru Rt F M*((one*one)*unit (succ d))+monus (d+d) d*(Ag*Ah)*(e*pw J (succ d)))*D)
      (ε₁*(e*pw J (succ d)*((one*one)*unit (succ d)))))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (polarModel K rb q0 r0 Ru Wu Rt Wt (qadd c (qmul μ (qmul (radiusPoint one (num 8)) v))))
        (evaluate H (qmul (radiusPoint one (num 8)) v)))
      (evaluate (truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) H d d d)
        (qmul (radiusPoint one (num 8)) v)) ε₁ D :=
  distance_radius_mono _ _ _ _ _ _
    (positive_product _ _
      (positive_product _ _ he
        (GaussianPolynomialPerturbation.power_positive J (succ d) (le_trans Common.one_le_two hJ)))
      (positive_product _ _ (positive_product _ _ (le_refl one) (le_refl one)) (unit_positive (succ d))))
    hD payModel
    (model_point_inner K rb q0 r0 Ru Wu Rt Wt c μ d H e F M J U V R Ag Ah v he hF hJ hV far bnd hμ reachJ
      hH hR capG capH hv)

/-- **The far-right link in the form of the pole sum.** A distance from the reference model
`chartModel` at `z` is a distance from the weighted pole sum with `q0 = G(r0)`. -/
theorem far_link_of_chart (K rb κ f r0 Ru Wu Rt Wt z e F S ε D : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU : Γ ⊢[PRAAx] factorsApart Ru z e F) (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT : Γ ⊢[PRAAx] factorsApart Rt z e F) (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub z r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r0)) e F)
    (farC : Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f r0 Ru Rt z) S ε D) :
    Γ ⊢[PRAAx] distanceBounded
      (polarModel K rb (logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0)) r0
        Ru Wu Rt Wt z) S ε D :=
  distance_congr
    (regular_eq_reference K rb κ f r0 Ru Wu Rt Wt z e F he hF hκ hWu hWt farU farU0 farU1 farT farT0
      farT1 far0 far1) (.eqRefl _) (.eqRefl _) (.eqRefl _) farC

#print axioms inner_point
#print axioms model_point
#print axioms model_point_inner
#print axioms model_point_scaled
#print axioms far_link_of_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StartOverlapModel
