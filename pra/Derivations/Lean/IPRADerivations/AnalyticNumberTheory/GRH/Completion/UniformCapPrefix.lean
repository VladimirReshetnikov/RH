import IPRADerivations.AnalyticNumberTheory.GRH.Completion.UniformCapChart
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialPrefixZero

/-!
# The low prefix of a long chart of the model as a chart of its own

`UniformCapChart` caps the low prefixes `truncatedTable (zeroFreeChart … c μ D) D d` of a long chart
of the model without partial fractions at `s = 0`. That the low prefix of the degree `d` of the
chart of the degree `D` is the chart `zeroFreeChart … c μ d` of the degree `d` (prefix compatibility
of the charts as coefficient lists) is not proved in the tree. This module names the prefix,

  `prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d = truncatedTable (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) D d`,

and states for it what a chart of a continuation is asked for, so that it can be used in the place
of `zeroFreeChart … c μ d` without the compatibility:

* `prefix_chart_length`: its length is `d + 1`;
* `prefix_chart_zero`: **its value at the centre**:
  `|zeroFreeModel(c) − prefixChart(0)| ≤ centreNum/(e·e₀·J^(D+1))` for every `J ≥ 2`: the value at
  zero of a low prefix is the value at zero of the long chart (`GaussianPolynomialLowPrefix.truncated_zero`), so
  the error at the centre decays in the LONG degree `D`; the root counts in `centreNum` are paid by
  `D`, not by the degree `d` of the continuation;
* `prefix_chart_cap`: `|prefixChart(r·w)| ≤ 4·A` for `|w| ≤ 1/2` (`UniformCapChart.zero_free_prefix_cap`);
* `prefix_chart_error`: `|zeroFreeModel(c + μ·(r·w)) − prefixChart(r·w)| ≤ (1 + 2·A)/2^(d+1)` for
  `|w| ≤ 1/2` (`UniformCapChart.zero_free_prefix_error`).

In all four the lengths of the root lists occur only in lower bounds on the long degree `D`
(`chartErrNum ≤ e·e₀·2^(D+1)`, `chartErrNum·2^(d+1) ≤ e·e₀·2^(D+1)`, and `centreNum` over
`J^(D+1)`).

Not proved here: the hypotheses of the statements of `UniformCapChart` and of
`ZeroFreeModelChart.zero_free_chart_zero`; the change of centre (`chartOverlap`) of two consecutive
prefix charts (it follows from `prefix_chart_error` at the two centres at a common point of the
plane, after the chart points `v/8` and `(4+v)/8` are written as `r·w`, `|w| ≤ 1/2`; this
reparametrisation is not done here); canonical coefficients of the prefix.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qadd qmul qzero canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open AnchorGermTruncation (truncatedTable truncated_length subst_truncatedTable)
open GaussianPolynomialLowPrefix (truncated_zero)
open PoleSumChart (polarApart)
open ZeroFreeModelAlgebra (zeroFreeModel)
open ZeroFreeModelChart (zeroFreeBounds zeroFreeChart subst_zeroFreeChart zero_free_chart_length
  zero_free_chart_zero centreNum)
open UniformCapChart (modelCircle chartErrNum zero_free_prefix_cap zero_free_prefix_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The low prefix of the degree `d` of the chart of the degree `D` of the model. -/
def prefixChart (K rb κ r0 Ru Wu Rt Wt c μ D d : PTm n) : PTm n :=
  truncatedTable (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ D) D d

ipra_subst prefixChart [subst_truncatedTable, subst_zeroFreeChart]

theorem prefix_chart_length (K rb κ r0 Ru Wu Rt Wt c μ D d : PTm n) :
    Γ ⊢[PRAAx] length (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) ≐ succ d :=
  truncated_length _ _ _

/-- **The prefix chart at zero against the model at the centre**: the error decays in the long
degree `D`. -/
theorem prefix_chart_zero (K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M J : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M) :
    Γ ⊢[PRAAx] distanceBounded (zeroFreeModel K rb κ r0 Ru Wu Rt Wt c)
      (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) qzero)
      (centreNum Ru Rt e F e₀ F₀ M) ((e*e₀)*pw J (succ D)) :=
  distance_congr (.eqRefl _)
    (truncated_zero _ D d (zero_free_chart_length K rb κ r0 Ru Wu Rt Wt c μ D)).eqSymm (.eqRefl _)
    (.eqRefl _)
    (zero_free_chart_zero K rb κ r0 Ru Wu Rt Wt c μ D e F e₀ F₀ M J he hF he₀ hF₀ hJ hc far far0
      bnd)

/-- **The cap of the prefix chart on `|ζ| ≤ r/2`: `4·A`**, `A ≥ Bn/Bd + 1` for a bound `Bn/Bd` of
the model on the circle `|ζ| = r`. -/
theorem prefix_chart_cap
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
      (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) (qmul (radiusPoint r one) w))
      (A*succ one+A*succ one) one :=
  zero_free_prefix_cap K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A w he hF he₀ hF₀ hV
    hr hBd hd far far0 bnd hμ reach reach₀ guard hA model hw

/-- **The prefix chart against the model on `|ζ| ≤ r/2`**: `(1 + 2·A)/2^(d+1)`. -/
theorem prefix_chart_error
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
      (evaluate (prefixChart K rb κ r0 Ru Wu Rt Wt c μ D d) (qmul (radiusPoint r one) w))
      (one+A*succ one) (unit (succ d)) :=
  zero_free_prefix_error K rb κ r0 Ru Wu Rt Wt c μ D d e F e₀ F₀ M U V r Bn Bd A w he hF he₀ hF₀ hV
    hr hBd hd far far0 bnd hμ reach reach₀ guard hA model hw

#print axioms prefix_chart_length
#print axioms prefix_chart_zero
#print axioms prefix_chart_cap
#print axioms prefix_chart_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapPrefix
