import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumChart
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.CongruenceTactic

/-!
# The dictionary of the model values at one point of the chart

## The reference formula

`Lib/Analytic/Landau.lean`, line 229: `Ψ(s) = K/(s − β) − Φ(s)`; the residue of `Ψ` at an untwisted
zero `ρ` is `−n/(φ·ρ(1 − ρ))` (line 232 with `New/Reduction/Zeros/PrimeError.lean`, lines 452–456):
negative for real `ρ ∈ (0, 1)`. In the finite model this is the sign of the factor `−c(s)`,
`c(s) = 1/(f·s·(1 − s))`, in front of the untwisted root sum.

## The three forms of the model at a point `z` of the chart (`s = z − r0`, `β = rb − r0`)

* `PoleSumAlgebra.polarModel K rb q0 r0 Ru Wu Rt Wt z`: the weighted pole sum, whose germs the
  continuation carries (`PoleSumChart.polarChart`);
* `WeightedContourNode.chartModel K rb κ f r0 Ru Rt z`
  `= ReferenceModelAlgebra.referenceValue K (rb − r0) κ f (Σ_u 1/(z − r)) (Σ_t 1/(z − r)) (z − r0)`:
  the reference formula with the root sums in the chart coordinate;
* `C(s) − c(s)·(Σ_u − Σ_t)(z)` with `C = ReferenceModelAlgebra.regular K (rb − r0) κ f s` and
  `c = ReferenceModelAlgebra.factor f s`: the shape `RealSignTest.modelAt` of the real sign test.

`ReferenceModelAlgebra.referenceModel K b κ f Ru′ Rt′ s` is the second form for root lists `Ru′`,
`Rt′` in the PLANE coordinate (root sums at `s`). The chart model is not rewritten to it (that
would need the lists shifted by `r0`); the split below is stated for the chart model directly,
which is what `RealClusterTest.real_sign_cluster` consumes.

Results (arbitrary terms):

* `chart_model_split`: `chartModel … z ≐ C(z − r0) − c(z − r0)·(Σ_u(z) − Σ_t(z))`, from
  `|z − (r0 + 1)| ≥ e/F` (`ReferenceModelAlgebra.reference_value_split` at `s = z − r0`);
* `polar_residue_congr`: the pole-sum model is invariant under a derived equation of the residue
  at `s = 0`;
* `polar_model_split`: `polarModel K rb q0 r0 Ru Wu Rt Wt z ≐ C − c·(Σ_u − Σ_t)`, by
  `PoleSumAlgebra.regular_eq_reference` and `chart_model_split`;
* `scaled_polar_model`: `lam·polarModel(z) ≐ lam·C − (lam·c)·(Σ_u − Σ_t)`: the model of the sign
  test with the regular part `lam·C` and the factor `lam·c`.

Hypotheses of `polar_model_split` and `scaled_polar_model` (none proved here): `1 ≤ e`, `1 ≤ F`;
`hq0`: `q0 ≐ G(r0)` and `hκ`: `κ ≐ G(r0 + 1)`, `G = logMean f Σ_u Σ_t` (the residue at `s = 0` and
the constant are the values of the root-sum form; that the constants of the continued transform
are these values is not derived); the weights `hWu`, `hWt` (`PoleSumAlgebra.weightsFrom`); the
separations `e/F` of every entry of `Ru`, `Rt` from `z`, `r0`, `r0 + 1`, and of `z` from `r0` and
`r0 + 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower lower_congr reciprocal_identity_of_lower)
open GaussianRationalRootLogDerivative (rootSum)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open WeightedContourNode (chartModel)
open ReferenceModelAlgebra (logMean regular factor reference_value_split lower_reflect)
open PoleSumAlgebra (polarModel weightsFrom regular_eq_reference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem chart_gap (z r0 : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub z r0) qone ≐ qsub z (chartOne r0) := by
  ipra_gauss_eq using [chartOne]

/-- **The chart model, split**: `chartModel … z ≐ C(z − r0) − c(z − r0)·(Σ_u(z) − Σ_t(z))` at a
point with `|z − (r0 + 1)| ≥ e/F`. -/
theorem chart_model_split (K rb κ f r0 Ru Rt z e F : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (far1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r0)) e F) :
    Γ ⊢[PRAAx] chartModel K rb κ f r0 Ru Rt z ≐
      qsub (regular K (qsub rb r0) κ f (qsub z r0))
        (qmul (factor f (qsub z r0))
          (qsub (rootSum Ru (length Ru) z) (rootSum Rt (length Rt) z))) :=
  have l1 : Γ ⊢[PRAAx] lower (qsub (qsub z r0) qone) e F :=
    lower_congr (chart_gap z r0).eqSymm (.eqRefl _) (.eqRefl _) far1
  reference_value_split K (qsub rb r0) κ f (rootSum Ru (length Ru) z) (rootSum Rt (length Rt) z)
    (qsub z r0) (reciprocal_identity_of_lower _ e F he hF l1)
    (reciprocal_identity_of_lower _ e F he hF (lower_reflect (qsub z r0) qone e F l1))

/-- The pole-sum model is invariant under a derived equation of the residue at `s = 0`. -/
theorem polar_residue_congr {K rb q0 q0' r0 Ru Wu Rt Wt z : PTm n} (h : Γ ⊢[PRAAx] q0 ≐ q0') :
    Γ ⊢[PRAAx] polarModel K rb q0 r0 Ru Wu Rt Wt z ≐ polarModel K rb q0' r0 Ru Wu Rt Wt z := by
  ipra_congr (polarModel (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl K, .eqRefl rb, h, .eqRefl r0, .eqRefl Ru, .eqRefl Wu, .eqRefl Rt, .eqRefl Wt,
      .eqRefl z]

/-- **The pole-sum model, split**: `polarModel(z) ≐ C(z − r0) − c(z − r0)·(Σ_u(z) − Σ_t(z))`. -/
theorem polar_model_split (K rb q0 κ f r0 Ru Wu Rt Wt z e F : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU : Γ ⊢[PRAAx] factorsApart Ru z e F) (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT : Γ ⊢[PRAAx] factorsApart Rt z e F) (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub z r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r0)) e F) :
    Γ ⊢[PRAAx] polarModel K rb q0 r0 Ru Wu Rt Wt z ≐
      qsub (regular K (qsub rb r0) κ f (qsub z r0))
        (qmul (factor f (qsub z r0))
          (qsub (rootSum Ru (length Ru) z) (rootSum Rt (length Rt) z))) :=
  (polar_residue_congr hq0).eqTrans
    ((regular_eq_reference K rb κ f r0 Ru Wu Rt Wt z e F he hF hκ hWu hWt farU farU0 farU1 farT
        farT0 farT1 far0 far1).eqSymm.eqTrans
      (chart_model_split K rb κ f r0 Ru Rt z e F he hF far1))

private theorem scaled_split (lam C k S : PTm n) :
    Γ ⊢[PRAAx] qmul lam (qsub C (qmul k S)) ≐ qsub (qmul lam C) (qmul (qmul lam k) S) := by
  ipra_gauss_eq

/-- **The scaled pole-sum model in the shape of the sign test**:
`lam·polarModel(z) ≐ lam·C − (lam·c)·(Σ_u − Σ_t)`. -/
theorem scaled_polar_model (K rb q0 κ f r0 Ru Wu Rt Wt z e F lam : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU : Γ ⊢[PRAAx] factorsApart Ru z e F) (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT : Γ ⊢[PRAAx] factorsApart Rt z e F) (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub z r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub z (chartOne r0)) e F) :
    Γ ⊢[PRAAx] qmul lam (polarModel K rb q0 r0 Ru Wu Rt Wt z) ≐
      qsub (qmul lam (regular K (qsub rb r0) κ f (qsub z r0)))
        (qmul (qmul lam (factor f (qsub z r0)))
          (qsub (rootSum Ru (length Ru) z) (rootSum Rt (length Rt) z))) :=
  (qmul_congr (.eqRefl lam)
      (polar_model_split K rb q0 κ f r0 Ru Wu Rt Wt z e F he hF hq0 hκ hWu hWt farU farU0 farU1
        farT farT0 farT1 far0 far1)).eqTrans
    (scaled_split lam _ _ _)

#print axioms chart_model_split
#print axioms polar_model_split
#print axioms scaled_polar_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreModel
