import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermProduct
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialPrefixZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumChart
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.CongruenceTactic

/-! Evaluation of pole charts and truncated products at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumChartZero

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul qzero canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_zero_right)
open AnchorGermProduct (truncatedProduct)
open PoleSumAlgebra (polarModel)
open PoleSumChart (polarApart polarBounds polarRadius polarChart polar_chart_length
  polar_chart_evaluation polar_germ_error polar_model_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianPolynomialLowPrefix (evaluate_zero evaluate_congr truncated_zero truncated_product_zero)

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
    (polar_model_congr (by ipra_gauss_eq with [hc]))
    (polar_chart_evaluation K rb q0 r0 Ru Wu Rt Wt c μ d qzero).eqSymm (.eqRefl _) (.eqRefl _)
    (polar_germ_error K rb q0 r0 Ru Wu Rt Wt c d e F M J (qmul μ qzero) he hF hJ far bnd
      (bound_congr (qmul_zero_right μ).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded e (J*F) (by ipra_pos [hJ, hF]))))

#print axioms truncated_product_zero
#print axioms polar_chart_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumChartZero
