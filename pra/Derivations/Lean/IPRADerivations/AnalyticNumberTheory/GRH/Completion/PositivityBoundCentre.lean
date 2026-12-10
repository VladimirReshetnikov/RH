import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundAbstract
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreGerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelReal
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The one-sided bound of the untwisted root sum at the centre of a germ of the headed model

## The reference formula

`Lib/Analytic/Landau.lean`, line 229: `Ψ(s) = K/(s − β) − Φ(s)`; at a real point of `(β, 1)` the
untwisted root sum enters `Ψ` with the factor `−c(s)`, `c(s) = 1/(f·s·(1 − s)) > 0`
(`LastCentreModel.chart_model_split`).

## The values at the centre

For a chart `Gc = polarChart K rb q0 r0 Ru Wu Rt Wt c μ d` of the pole sum at the centre `c` and the
anchor germ `Ha = scaled (anchorGerm κa d) lam`, at the code
`0 = qmul (radiusPoint 1 8) qzero` of the centre (`AgreementEndpointCentre.centrePoint`):

* `anchor_centre_value`: `Ha(0) ≐ lam·1` (exact);
* `headed_value_form`: `Gc(0)·Ha(0) − (Hp − Hm)·Ha(0) ≐ lam·(Gc(0) − (Hp − Hm))`, with `Gc(0)` the
  value at `qzero`;
* `chart_centre_model`: `|Gc(0) − (C − k·(Σ_u − Σ_t)(c))| ≤ A/(e·J^(d+1))`,
  `C = regular K (rb − r0) κ f (c − r0)`, `k = factor f (c − r0)`, `A = polarRadius Ru Rt F Mw`
  (`LastCentreGerm.polar_chart_zero`, `LastCentreModel.polar_model_split`).

## The bound

* `centre_upper`: for a value `W` with `re W ≥ 0` and
  `|W − (Gc(0)·Ha(0) − (Hp − Hm)·Ha(0))| ≤ E₁` (the conclusion of `HeadGermCentre.headed_centre`,
  with `Hp`, `Hm` the values of the two halves of the head):

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + A/(e·J^(d+1)) + Bc + Bm)·kv/kl`

  (`PositivityBoundAbstract.upperNum`, `upperDen` with `E₂ = A/(e·J^(d+1))`).

Hypotheses of `centre_upper` (none proved here):
* the continuation: `window`, `agree`, `1 ≤ E1d`;
* the head: `re Hp ≥ 0`, `|Hm| ≤ Bmn/Bmd`, `1 ≤ Bmd`;
* the anchor value: `lam` nonnegative real, `|lam| ≥ ll/ld`, `1 ≤ ll`, `1 ≤ ld`;
* the germ: `1 ≤ e`, `1 ≤ F`, `2 ≤ J`, `c` canonical, `far` (`polarApart`), `bnd` (`polarBounds`);
* the dictionary: `hq0`, `hκ` (`q0 ≐ G(r0)`, `κ ≐ G(r0 + 1)`), the weights `hWu`, `hWt`, the
  separations `e/F` of the roots from `r0`, `r0 + 1` and of `c` from `r0 + 1`;
* the explicit part at `s = c − r0`: `|C| ≤ Bcn/Bcd`, `k` nonnegative real with `|k| ≥ kl/kv`,
  `1 ≤ kl`, `1 ≤ kv`, `1 ≤ Bcd` (suppliers at a real point of `[1/2, 1)`:
  `ReferenceModelReal.regular_bounded`, `factor_positive`, `factor_lower` with `kl/kv = 1/Q`).

* `centre_upper_real`: the explicit part discharged at a real point of `[1/2, 1)` for
  `f = naturalPoint Q`: with `s = c − r0` nonnegative real, `|s| ≥ 1/2`, `1 − s` nonnegative real,
  `|1 − s| ≥ 1/m₂`, `|s − β| ≥ 1/m₁` (`β = rb − r0`), `|K| ≤ Kn`, `|κ| ≤ kn`:

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + A/(e·J^(d+1)) + Bc + Bm)·Q`,
      `Bc = Kn·m₁ + kn·m₂ + 2·m₂/Q`

  (`ReferenceModelReal.regular_bounded`, `factor_positive`, `factor_lower`: `kl/kv = 1/Q`).

No bound of the twisted root sum, no upper bound of `lam` or of the factor, and no count of roots
(beyond the lengths inside `polarRadius`, divided by `J^(d+1)`) enters.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalValueBounds (upper)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate qmul qzero canonical positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr qmul_zero_right)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianPositiveRealArithmetic (sign positive)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open AnchorGermTable (anchorGerm)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarChart)
open LastCentreGerm (anchor_scaled_zero polar_chart_zero)
open LastCentreModel (polar_model_split)
open PositivityBoundAbstract (positivity_upper upperNum upperDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The code of the centre is zero. -/
theorem centre_code : Γ ⊢[PRAAx] qmul (radiusPoint one (num 8)) (qzero : PTm n) ≐ qzero :=
  qmul_zero_right (radiusPoint one (num 8))

/-- **The anchor germ at the centre**: `(lam·anchorGerm κa d)(0) ≐ lam·1`. -/
theorem anchor_centre_value (κa d lam : PTm n) :
    Γ ⊢[PRAAx] evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero) ≐
      qmul lam qone :=
  (LastCentreGerm.evaluate_congr centre_code).eqTrans (anchor_scaled_zero κa d lam)

private theorem collect (g hp hm l : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul g (qmul l qone)) (qmul (qsub hp hm) (qmul l qone)) ≐
      qmul l (qsub g (qsub hp hm)) := by
  ipra_gauss_eq

/-- **The value of the headed product at the centre**:
`Gc(0)·Ha(0) − (Hp − Hm)·Ha(0) ≐ lam·(Gc(0) − (Hp − Hm))`. -/
theorem headed_value_form (Gc κa d lam Hp Hm : PTm n) :
    Γ ⊢[PRAAx]
      qsub (qmul (evaluate Gc (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero)))
        (qmul (qsub Hp Hm)
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero))) ≐
      qmul lam (qsub (evaluate Gc qzero) (qsub Hp Hm)) :=
  (qsub_congr
      (qmul_congr (LastCentreGerm.evaluate_congr centre_code) (anchor_centre_value κa d lam))
      (qmul_congr (.eqRefl _) (anchor_centre_value κa d lam))).eqTrans
    (collect _ Hp Hm lam)

/-- **The chart of the pole sum at the centre against the split model**:
`|Gc(0) − (C − k·(Σ_u − Σ_t)(c))| ≤ A/(e·J^(d+1))`. -/
theorem chart_centre_model (K rb q0 κ f r0 Ru Wu Rt Wt c μ d e F Mw J : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) qzero)
      (qsub (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
        (qmul (ReferenceModelAlgebra.factor f (qsub c r0))
          (qsub (rootSum Ru (length Ru) c) (rootSum Rt (length Rt) c))))
      (polarRadius Ru Rt F Mw) (e*pw J (succ d)) :=
  distance_symmetric _ _ _ _
    (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _))
    (distance_congr
      (polar_model_split K rb q0 κ f r0 Ru Wu Rt Wt c e F he hF hq0 hκ hWu hWt far.andE₂.andE₁
        farU0 farU1 far.andE₁ farT0 farT1 far.andE₂.andE₂.andE₂ far1)
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (polar_chart_zero K rb q0 r0 Ru Wu Rt Wt c μ d e F Mw J he hF hJ hc far bnd))

/-- **The one-sided bound of the untwisted root sum at the centre of a germ of the headed model.**
`re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + A/(e·J^(d+1)) + Bc + Bm)·kv/kl`. -/
theorem centre_upper (W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J E1n E1d ll ld Bmn Bmd kl kv Bcn Bcd : PTm n)
    -- the continuation
    (window : Γ ⊢[PRAAx] sign (fstT W))
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (qsub
        (qmul (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
            (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero)))
        (qmul (qsub Hp Hm)
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero))))
      E1n E1d)
    (hE1 : Γ ⊢[PRAAx] le one E1d)
    -- the head
    (headPos : Γ ⊢[PRAAx] sign (fstT Hp)) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (hBm : Γ ⊢[PRAAx] le one Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamPos : Γ ⊢[PRAAx] positive lam) (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the explicit part at `s = c − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bcn Bcd)
    (weightPos : Γ ⊢[PRAAx] positive (ReferenceModelAlgebra.factor f (qsub c r0)))
    (weightLower : Γ ⊢[PRAAx] lower (ReferenceModelAlgebra.factor f (qsub c r0)) kl kv) :
    Γ ⊢[PRAAx] upper (fstT (rootSum Ru (length Ru) c)) (fstT (rootSum Rt (length Rt) c))
      (upperNum E1n E1d ll ld Bmn Bmd (polarRadius Ru Rt F Mw) (e*pw J (succ d)) kv Bcn Bcd)
      (upperDen E1d ll Bmd (e*pw J (succ d)) kl Bcd) :=
  positivity_upper W (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) qzero) Hp Hm lam
    (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
    (ReferenceModelAlgebra.factor f (qsub c r0)) (rootSum Ru (length Ru) c)
    (rootSum Rt (length Rt) c) E1n E1d ll ld Bmn Bmd (polarRadius Ru Rt F Mw) (e*pw J (succ d))
    kl kv Bcn Bcd hE1 hll hld hBm
    (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)) hkl hkv hBc window
    (distance_congr (.eqRefl _) (headed_value_form _ κa d lam Hp Hm) (.eqRefl _) (.eqRefl _) agree)
    lamPos lamLower headPos headNeg
    (chart_centre_model K rb q0 κ f r0 Ru Wu Rt Wt c μ d e F Mw J he hF hJ hc far bnd hq0 hκ hWu
      hWt farU0 farU1 farT0 farT1 far1)
    weightPos weightLower explicitPart

/-- **The one-sided bound at a real point of `[1/2, 1)`**, `f = naturalPoint Q`:
`re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + A/(e·J^(d+1)) + Kn·m₁ + kn·m₂ + 2·m₂/Q + Bm)·Q`. -/
theorem centre_upper_real (W K rb q0 κ Q r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J E1n E1d ll ld Bmn Bmd Kn kn m₁ m₂ : PTm n)
    -- the continuation
    (window : Γ ⊢[PRAAx] sign (fstT W))
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (qsub
        (qmul (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
            (qmul (radiusPoint one (num 8)) qzero))
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero)))
        (qmul (qsub Hp Hm)
          (evaluate (scaled (anchorGerm κa d) lam) (qmul (radiusPoint one (num 8)) qzero))))
      E1n E1d)
    (hE1 : Γ ⊢[PRAAx] le one E1d)
    -- the head
    (headPos : Γ ⊢[PRAAx] sign (fstT Hp)) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (hBm : Γ ⊢[PRAAx] le one Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamPos : Γ ⊢[PRAAx] positive lam) (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean (naturalPoint Q) (rootSum Ru (length Ru) r0)
      (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean (naturalPoint Q) (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal (naturalPoint Q)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal (naturalPoint Q))) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the real point `s = c − r0` and the constants
    (hQ : Γ ⊢[PRAAx] le one Q) (hm₁ : Γ ⊢[PRAAx] le one m₁) (hm₂ : Γ ⊢[PRAAx] le one m₂)
    (px : Γ ⊢[PRAAx] positive (qsub c r0)) (lx : Γ ⊢[PRAAx] lower (qsub c r0) one two)
    (p1 : Γ ⊢[PRAAx] positive (qsub qone (qsub c r0)))
    (l1 : Γ ⊢[PRAAx] lower (qsub qone (qsub c r0)) one m₂)
    (lb : Γ ⊢[PRAAx] lower (qsub (qsub c r0) (qsub rb r0)) one m₁)
    (hK : Γ ⊢[PRAAx] bounded K Kn one) (hκb : Γ ⊢[PRAAx] bounded κ kn one) :
    Γ ⊢[PRAAx] upper (fstT (rootSum Ru (length Ru) c)) (fstT (rootSum Rt (length Rt) c))
      (upperNum E1n E1d ll ld Bmn Bmd (polarRadius Ru Rt F Mw) (e*pw J (succ d)) Q
        ((Kn*m₁+kn*m₂)*Q+two*m₂) Q)
      (upperDen E1d ll Bmd (e*pw J (succ d)) one Q) :=
  centre_upper (W := W) (K := K) (rb := rb) (q0 := q0) (κ := κ) (f := naturalPoint Q) (r0 := r0)
    (Ru := Ru) (Wu := Wu) (Rt := Rt) (Wt := Wt) (c := c) (μ := μ) (d := d) (κa := κa) (lam := lam)
    (Hp := Hp) (Hm := Hm) (e := e) (F := F) (Mw := Mw) (J := J) (E1n := E1n) (E1d := E1d)
    (ll := ll) (ld := ld) (Bmn := Bmn) (Bmd := Bmd) (kl := one) (kv := Q)
    (Bcn := (Kn*m₁+kn*m₂)*Q+two*m₂) (Bcd := Q)
    (window := window) (agree := agree) (hE1 := hE1) (headPos := headPos) (headNeg := headNeg)
    (hBm := hBm) (hll := hll) (hld := hld) (lamPos := lamPos) (lamLower := lamLower)
    (he := he) (hF := hF) (hJ := hJ) (hc := hc) (far := far) (bnd := bnd) (hq0 := hq0) (hκ := hκ)
    (hWu := hWu) (hWt := hWt) (farU0 := farU0) (farU1 := farU1) (farT0 := farT0) (farT1 := farT1)
    (far1 := far1) (hkl := le_refl one) (hkv := hQ) (hBc := hQ)
    (explicitPart := ReferenceModelReal.regular_bounded K (qsub rb r0) κ Q (qsub c r0) Kn kn m₁ m₂
      hQ hm₁ hm₂ lx l1 lb hK hκb)
    (weightPos := ReferenceModelReal.factor_positive Q (qsub c r0) m₂ hQ hm₂ (qsub_canonical c r0)
      px lx p1 l1)
    (weightLower := ReferenceModelReal.factor_lower Q (qsub c r0) m₂ hQ hm₂ (qsub_canonical c r0)
      px lx p1 l1)

#print axioms anchor_centre_value
#print axioms chart_centre_model
#print axioms centre_upper
#print axioms centre_upper_real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundCentre
