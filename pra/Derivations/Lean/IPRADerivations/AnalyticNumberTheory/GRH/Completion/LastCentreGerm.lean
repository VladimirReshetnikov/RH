import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumAnchor
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialPrefixZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumChartZero
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.CongruenceTactic

/-!
# The value at the centre of a germ of the anchored pole-sum model

Notation of `PoleSumChart`, `PoleSumAnchor`: the germ of the stage with the centre `c`, the step
vector `μ`, the degree `d`, the anchor rate `κ` and the anchor constant `lam` is the truncated
product

  `Q = truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) (scaled (anchorGerm κ d) lam) d d d`.

Its value at `ζ = 0` is the product of the constant coefficients:

* `evaluate_zero`: `P(0)` is the recoded last entry of a table of length `m + 1`;
* `truncated_zero`: a truncated table has the same value at `0`;
* `truncated_product_zero`: `truncatedProduct G H N M d (0) ≐ G(0)·H(0)` (exact: no tail, no guard);
* `anchor_scaled_zero`: `(lam·anchorGerm κ K)(0) ≐ lam·1`
  (`GaussianGammaCanonicalTailExponential.scalar_zero_point`);
* `germ_zero_value`: `Q(0) ≐ lam·polarChart(0)`;
* `polar_chart_zero`: `|polarModel(c) − polarChart(0)| ≤ A/(e·J^(d+1))`, `A = polarRadius`, for
  every `J ≥ 2` (`PoleSumChart.polar_germ_error` at `w = μ·0`; the tree has no exact statement
  `polarGerm(0) ≐ polarModel(c)`, so the error term of the germ is kept);
* `germ_centre_link`: **with `|lam| ≤ lu/ld`,
  `|Q(centrePoint) − lam·polarModel(c)| ≤ lu·A/(ld·e·J^(d+1))`**, at the code
  `centrePoint = qmul (radiusPoint 1 8) qzero` of `ζ = 0` used by the agreement on the inner disk.

Hypotheses of `germ_centre_link`: `1 ≤ e`, `1 ≤ F`, `2 ≤ J`, `1 ≤ ld`, `c` canonical, the
separations `polarApart rb r0 Ru Rt c e F` of the centre, the bounds `polarBounds … M` and
`|lam| ≤ lu/ld`. None is proved here. Nothing is assumed about `μ`, `κ` or `d`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreGerm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate qmul qzero canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qmul_zero_right)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open AnchorGermTable (anchorGerm anchor_evaluation)
open AnchorGermProduct (truncatedProduct)
open PoleSumAlgebra (polarModel)
open PoleSumChart (polarApart polarBounds polarRadius polarChart polar_chart_length
  polar_chart_evaluation polar_germ_error polar_model_congr)
open PoleSumAnchor (anchor_scaled_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The value of a table at zero -/

export GaussianPolynomialLowPrefix (evaluate_zero evaluate_congr truncated_zero truncated_product_zero)

/-! ### The anchor factor at zero -/

/-- `(lam·anchorGerm κ K)(0) ≐ lam·1`. -/
theorem anchor_scaled_zero (κ K lam : PTm n) :
    Γ ⊢[PRAAx] evaluate (scaled (anchorGerm κ K) lam) qzero ≐ qmul lam qone :=
  (evaluation_linearity (anchorGerm κ K) lam qzero).eqTrans
    (qmul_congr (.eqRefl lam)
      ((anchor_evaluation κ K qzero).eqTrans
        ((GaussianRationalFiniteSum.sum_index_congr _ (.eqRefl _) (qmul_zero_right κ)).eqTrans (scalar_zero_point K))))

/-- **The germ of the anchored pole-sum model at zero**: `Q(0) ≐ lam·polarChart(0)`. -/
theorem germ_zero_value (K rb q0 r0 Ru Wu Rt Wt c μ d κ lam : PTm n) :
    Γ ⊢[PRAAx]
      evaluate (truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
        (scaled (anchorGerm κ d) lam) d d d) qzero ≐
      qmul lam (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) qzero) :=
  (truncated_product_zero _ _ d d d (polar_chart_length K rb q0 r0 Ru Wu Rt Wt c μ d)
      (anchor_scaled_length κ d lam)).eqTrans
    ((qmul_congr (.eqRefl _) (anchor_scaled_zero κ d lam)).eqTrans (by ipra_gauss_eq))

/-! ### The chart of the pole sum at zero -/

/-- **The chart at zero against the model at the centre**: `|polarModel(c) − polarChart(0)| ≤
A/(e·J^(d+1))` for every `J ≥ 2`. -/
theorem polar_chart_zero (K rb q0 r0 Ru Wu Rt Wt c μ d e F M J : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M) :
    Γ ⊢[PRAAx] distanceBounded (polarModel K rb q0 r0 Ru Wu Rt Wt c)
      (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) qzero)
      (polarRadius Ru Rt F M) (e*pw J (succ d)) :=
  PoleSumChartZero.polar_chart_zero K rb q0 r0 Ru Wu Rt Wt c μ d e F M J he hF hJ hc far bnd

/-! ### The link -/

/-- **The germ value at the centre against the scaled model**: with `|lam| ≤ lu/ld`,
`|Q(centrePoint) − lam·polarModel(c)| ≤ lu·A/(ld·e·J^(d+1))`. -/
theorem germ_centre_link (K rb q0 r0 Ru Wu Rt Wt c μ d κ lam e F M J lu ld : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hld : Γ ⊢[PRAAx] le one ld) (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hlam : Γ ⊢[PRAAx] bounded lam lu ld) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
        (scaled (anchorGerm κ d) lam) d d d) (qmul (radiusPoint one (num 8)) qzero))
      (qmul lam (polarModel K rb q0 r0 Ru Wu Rt Wt c))
      (lu*polarRadius Ru Rt F M) (ld*(e*pw J (succ d))) :=
  have hden := positive_product _ _ he (pw_one_le (by ipra_le! with [hJ] : Γ ⊢[PRAAx] le one J) (succ d))
  distance_congr
    ((evaluate_congr (qmul_zero_right (radiusPoint one (num 8)))).eqTrans
      (germ_zero_value K rb q0 r0 Ru Wu Rt Wt c μ d κ lam)).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ (positive_product _ _ hld hden)
      (distance_mul_left hld hden hlam
        (polar_chart_zero K rb q0 r0 Ru Wu Rt Wt c μ d e F M J he hF hJ hc far bnd)))

#print axioms truncated_product_zero
#print axioms germ_zero_value
#print axioms polar_chart_zero
#print axioms germ_centre_link

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreGerm
