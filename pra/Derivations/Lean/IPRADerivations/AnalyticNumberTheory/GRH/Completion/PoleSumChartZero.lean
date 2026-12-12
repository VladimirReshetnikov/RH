import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermProduct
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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate hornerF horner_succ qadd qmul qzero canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_zero_right)
open ChartDictionaryGerms (productTable product_table_length product_table_evaluation)
open AnchorGermTruncation (truncatedTable truncated_length)
open AnchorGermProduct (truncatedProduct)
open PoleSumAlgebra (polarModel)
open PoleSumChart (polarApart polarBounds polarRadius polarChart polar_chart_length
  polar_chart_evaluation polar_germ_error polar_model_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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
          (entry_congr (.eqRefl P) (by ipra_rw [monus_self, monus_zero] : Γ ⊢[PRAAx] _ ≐ D)))).eqTrans
      (evaluate_zero P D hP).eqSymm)

/-- **The truncated product at zero is the product of the values at zero.** -/
theorem truncated_product_zero (G H N M d : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ N)
    (hH : Γ ⊢[PRAAx] length H ≐ succ M) :
    Γ ⊢[PRAAx] evaluate (truncatedProduct G H N M d) qzero ≐
      qmul (evaluate G qzero) (evaluate H qzero) :=
  (truncated_zero (productTable G H N M) (N+M) d (product_table_length G H N M)).eqTrans
    (product_table_evaluation G H N M qzero hG hH)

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
