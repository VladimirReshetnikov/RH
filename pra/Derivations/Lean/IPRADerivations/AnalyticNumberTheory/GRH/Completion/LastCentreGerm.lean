import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumAnchor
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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate hornerF horner_succ qadd qmul qzero canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open ChartDictionaryGerms (productTable product_table_length product_table_evaluation)
open AnchorGermTable (anchorGerm anchor_evaluation)
open AnchorGermTruncation (truncatedTable truncated_length)
open AnchorGermProduct (truncatedProduct)
open PoleSumAlgebra (polarModel)
open PoleSumChart (polarApart polarBounds polarRadius polarGerm polarChart polar_chart_length
  polar_chart_evaluation polar_germ_error polar_model_congr)
open PoleSumAnchor (anchor_scaled_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The value of a table at zero -/

/-- `P(0)` is the recoded last entry of a table of length `m + 1`. -/
theorem evaluate_zero (P m : PTm n) (h : Γ ⊢[PRAAx] length P ≐ succ m) :
    Γ ⊢[PRAAx] evaluate P qzero ≐ qadd qzero (entry P m) :=
  (congrAp3 hornerF h (.eqRefl P) (.eqRefl qzero)).eqTrans
    ((horner_succ P qzero m).eqTrans (qadd_congr (qmul_zero_right _) (.eqRefl _)))

theorem evaluate_congr {P z z' : PTm n} (h : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] evaluate P z ≐ evaluate P z' := by
  ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [.eqRefl P, h]

/-- **A truncated table has the same value at zero.** -/
theorem truncated_zero (P D d : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D) :
    Γ ⊢[PRAAx] evaluate (truncatedTable P D d) qzero ≐ evaluate P qzero :=
  (evaluate_zero (truncatedTable P D d) d (truncated_length P D d)).eqTrans
    ((qadd_congr (.eqRefl qzero)
        ((GaussianPolynomialLowPrefix.polynomial_lookup P D d d (le_refl d)).eqTrans
          (entry_congr (.eqRefl P)
            ((congrMonus (.eqRefl D) (monus_self d)).eqTrans (monus_zero D))))).eqTrans
      (evaluate_zero P D hP).eqSymm)

/-- **The truncated product at zero is the product of the values at zero.** -/
theorem truncated_product_zero (G H N M d : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) :
    Γ ⊢[PRAAx] evaluate (truncatedProduct G H N M d) qzero ≐
      qmul (evaluate G qzero) (evaluate H qzero) :=
  (truncated_zero (productTable G H N M) (N+M) d (product_table_length G H N M)).eqTrans
    (product_table_evaluation G H N M qzero hG hH)

/-! ### The anchor factor at zero -/

theorem scalar_sum_congr {q q' K : PTm n} (h : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] scalarSum q K ≐ scalarSum q' K := by
  ipra_congr (scalarSum (var 0) (var 1) : PTm 2) with [h, .eqRefl K]

/-- `(lam·anchorGerm κ K)(0) ≐ lam·1`. -/
theorem anchor_scaled_zero (κ K lam : PTm n) :
    Γ ⊢[PRAAx] evaluate (scaled (anchorGerm κ K) lam) qzero ≐ qmul lam qone :=
  (evaluation_linearity (anchorGerm κ K) lam qzero).eqTrans
    (qmul_congr (.eqRefl lam)
      ((anchor_evaluation κ K qzero).eqTrans
        ((scalar_sum_congr (qmul_zero_right κ)).eqTrans (scalar_zero_point K))))

private theorem swap_unit (g l : PTm n) : Γ ⊢[PRAAx] qmul g (qmul l qone) ≐ qmul l g := by
  ipra_gauss_eq

/-- **The germ of the anchored pole-sum model at zero**: `Q(0) ≐ lam·polarChart(0)`. -/
theorem germ_zero_value (K rb q0 r0 Ru Wu Rt Wt c μ d κ lam : PTm n) :
    Γ ⊢[PRAAx]
      evaluate (truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
        (scaled (anchorGerm κ d) lam) d d d) qzero ≐
      qmul lam (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) qzero) :=
  (truncated_product_zero _ _ d d d (polar_chart_length K rb q0 r0 Ru Wu Rt Wt c μ d)
      (anchor_scaled_length κ d lam)).eqTrans
    ((qmul_congr (.eqRefl _) (anchor_scaled_zero κ d lam)).eqTrans (swap_unit _ lam))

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
  distance_congr
    (polar_model_congr
      ((qadd_congr (.eqRefl c) (qmul_zero_right μ)).eqTrans (qadd_zero_right c hc)))
    (polar_chart_evaluation K rb q0 r0 Ru Wu Rt Wt c μ d qzero).eqSymm (.eqRefl _) (.eqRefl _)
    (polar_germ_error K rb q0 r0 Ru Wu Rt Wt c d e F M J (qmul μ qzero) he hF hJ far bnd
      (bound_congr (qmul_zero_right μ).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded e (J*F)
          (positive_product J F (le_trans Common.one_le_two hJ) hF))))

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
  have hden : Γ ⊢[PRAAx] le one (e*pw J (succ d)) :=
    positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)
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
