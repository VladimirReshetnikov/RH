import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundCentre

/-!
# The one-sided bound of the untwisted root sum at the centre, for the model without partial fractions at `s = 0`

## The reference formula

`Lib/Analytic/Landau.lean`, line 229: `Ψ(s) = K/(s − β) − Φ(s)`; at a real point of `(β, 1)` the
untwisted root sum enters `Ψ` with the factor `−c(s)`, `c(s) = 1/(f·s·(1 − s)) > 0`
(`LastCentreModel.chart_model_split`). `ZeroFreeModelAlgebra.zero_free_split`: the model without
partial fractions at `s = 0` has the same split, `Ψ = C − c·(Σ_u − Σ_t)`.

## The values at the centre

For the chart `Gc = zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d` (`ZeroFreeModelChart`) and the anchor
germ `Ha = scaled (anchorGerm κa d) lam`:

* `zero_free_bounds_of_apart`: `zeroFreeBounds K κ Ru Wu Rt Wt M` for the lists of the reduced
  weights, from `|K|, |κ| ≤ M`, `|g| ≤ A` (`g = 1/f`), the separations `farU1`, `farT1` of the roots
  from `r1` and `A·F ≤ M·e`;
* `zero_free_centre_model`: `|Gc(0) − (C − k·(Σ_u − Σ_t)(c))| ≤ N/(e·e₀·J^(d+1))`,
  `C = regular K (rb − r0) κ f (c − r0)`, `k = factor f (c − r0)`,
  `N = centreNum Ru Rt e F e₀ F₀ M = M·2F·e₀ + M·2F₀·e + F₀·A + 2F₀·C'`
  (`A = polarRadius`, `C' = polarCap`): `ZeroFreeModelChart.zero_free_chart_zero` and
  `ZeroFreeModelAlgebra.zero_free_split`;
* `zero_free_centre_upper`: the conclusion of `PositivityBoundCentre.centre_upper`,

      `re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + N/(e·e₀·J^(d+1)) + Bc + Bm)·kv/kl`,

  for a value `W` with `re W ≥ 0` within `E₁` of `Gc(0)·Ha(0) − (Hp − Hm)·Ha(0)`;
* `zero_free_centre_upper_real`: the explicit part discharged at a real point of `[1/2, 1)` for
  `f = naturalPoint Q`, as in `PositivityBoundCentre.centre_upper_real`; there `e₀ = 1`, `F₀ = 2`
  and `far0` is the hypothesis `lx` (`|c − r0| ≥ 1/2`) of the real point: no new hypothesis.

Against `PositivityBoundCentre.centre_upper`: the hypotheses `hq0` (`q0 ≐ G(r0)`), `farU0`, `farT0`
(the roots at distance `e/F` from `r0`) are absent; `bnd : polarBounds K q0 Ru Wu Rt Wt Mw` (which
bounds `q0 = G(0)` and the weights `±(1/f)/((r0 − p)(r1 − p))`) is replaced by
`bnd : zeroFreeBounds K κ Ru Wu Rt Wt M` (`|K|, |κ| ≤ M` and the reduced weights
`±(1/f)/(r1 − p)`, bounded from `farU1`, `farT1` by
`ZeroFreeModelWeights.reduced_weights_bounded`); `hWu`, `hWt` are `reducedFrom` in place of
`weightsFrom` (`ZeroFreeModelWeights.reduced_list_from`); one hypothesis is added:
`far0 : |c − r0| ≥ e₀/F₀`.

Hypotheses of `zero_free_centre_upper` (none proved here):
* the continuation: `window`, `agree`, `1 ≤ E1d`;
* the head: `re Hp ≥ 0`, `|Hm| ≤ Bmn/Bmd`, `1 ≤ Bmd`;
* the anchor value: `lam` nonnegative real, `|lam| ≥ ll/ld`, `1 ≤ ll`, `1 ≤ ld`;
* the germ: `1 ≤ e, F, e₀, F₀`, `2 ≤ J`, `c` canonical, `far` (`polarApart`), `far0`, `bnd`;
* the dictionary: `hκ` (`κ ≐ G(r0 + 1)`), the weights `hWu`, `hWt`, the separations `e/F` of the
  roots from `r0 + 1` and of `c` from `r0 + 1`;
* the explicit part at `s = c − r0`, as in `centre_upper`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelCentre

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
open GaussianRationalReciprocal (reciprocal bounded_negative)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianPositiveRealArithmetic (sign positive)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open AnchorGermTable (anchorGerm)
open PoleSumChart (polarApart)
open PositivityBoundAbstract (positivity_upper upperNum upperDen)
open PositivityBoundCentre (headed_value_form)
open ZeroFreeModelAlgebra (reducedFrom zero_free_split)
open ZeroFreeModelChart (zeroFreeBounds zeroFreeChart centreNum zero_free_chart_zero)
open ZeroFreeModelWeights (reducedList reduced_list_from reduced_weights_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The bounds of the model from the separations of the roots from `s = 1` only**: for the lists
of the reduced weights `Wu = reducedList (−g) r0 Ru`, `Wt = reducedList g r0 Rt`, with `|g| ≤ A`,
`|K|, |κ| ≤ M`, every root at distance at least `e/F` from `r1`, and `A·F ≤ M·e`. -/
theorem zero_free_bounds_of_apart (K κ g r0 Ru Rt e F A M : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hK : Γ ⊢[PRAAx] bounded K M one) (hκb : Γ ⊢[PRAAx] bounded κ M one)
    (hg : Γ ⊢[PRAAx] bounded g A one)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (hM : Γ ⊢[PRAAx] le (A*F) (M*e)) :
    Γ ⊢[PRAAx] zeroFreeBounds K κ Ru (reducedList (qnegative g) r0 Ru) Rt (reducedList g r0 Rt) M := by
  unfold zeroFreeBounds
  exact .andI
    (reduced_weights_bounded _ Rt g r0 (length Rt) e F A M he hF (le_refl _)
      (reduced_list_from g r0 Rt) hg farT1 hM)
    (.andI
      (reduced_weights_bounded _ Ru (qnegative g) r0 (length Ru) e F A M he hF (le_refl _)
        (reduced_list_from (qnegative g) r0 Ru) (bounded_negative _ A one (le_refl one) hg) farU1 hM)
      (.andI hK hκb))

/-- **The chart at the centre against the split model**:
`|Gc(0) − (C − k·(Σ_u − Σ_t)(c))| ≤ N/(e·e₀·J^(d+1))`. -/
theorem zero_free_centre_model (K rb κ f r0 Ru Wu Rt Wt c μ d e F e₀ F₀ M J : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) qzero)
      (qsub (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
        (qmul (ReferenceModelAlgebra.factor f (qsub c r0))
          (qsub (rootSum Ru (length Ru) c) (rootSum Rt (length Rt) c))))
      (centreNum Ru Rt e F e₀ F₀ M) ((e*e₀)*pw J (succ d)) :=
  distance_symmetric _ _ _ _
    (positive_product _ _ (positive_product _ _ he he₀)
      (pw_one_le (le_trans Common.one_le_two hJ) _))
    (distance_congr
      (zero_free_split K rb κ f r0 Ru Wu Rt Wt c e F e₀ F₀ he hF he₀ hF₀ hκ hWu hWt far.andE₂.andE₁
        farU1 far.andE₁ farT1 far0 far1)
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (zero_free_chart_zero K rb κ r0 Ru Wu Rt Wt c μ d e F e₀ F₀ M J he hF he₀ hF₀ hJ hc far far0
        bnd))

/-- **The one-sided bound of the untwisted root sum at the centre of a germ of the headed model,
for the model without partial fractions at `s = 0`.**
`re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + N/(e·e₀·J^(d+1)) + Bc + Bm)·kv/kl`. -/
theorem zero_free_centre_upper (W K rb κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F e₀ F₀ M J E1n E1d ll ld Bmn Bmd kl kv Bcn Bcd : PTm n)
    -- the continuation
    (window : Γ ⊢[PRAAx] sign (fstT W))
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (qsub
        (qmul (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d)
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
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e₀ F₀)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    -- the dictionary
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal f)) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal f) r0 (length Rt))
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the explicit part at `s = c − r0`
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bcn Bcd)
    (weightPos : Γ ⊢[PRAAx] positive (ReferenceModelAlgebra.factor f (qsub c r0)))
    (weightLower : Γ ⊢[PRAAx] lower (ReferenceModelAlgebra.factor f (qsub c r0)) kl kv) :
    Γ ⊢[PRAAx] upper (fstT (rootSum Ru (length Ru) c)) (fstT (rootSum Rt (length Rt) c))
      (upperNum E1n E1d ll ld Bmn Bmd (centreNum Ru Rt e F e₀ F₀ M) ((e*e₀)*pw J (succ d)) kv Bcn Bcd)
      (upperDen E1d ll Bmd ((e*e₀)*pw J (succ d)) kl Bcd) :=
  positivity_upper W (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d) qzero) Hp Hm lam
    (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
    (ReferenceModelAlgebra.factor f (qsub c r0)) (rootSum Ru (length Ru) c)
    (rootSum Rt (length Rt) c) E1n E1d ll ld Bmn Bmd (centreNum Ru Rt e F e₀ F₀ M)
    ((e*e₀)*pw J (succ d)) kl kv Bcn Bcd hE1 hll hld hBm
    (positive_product _ _ (positive_product _ _ he he₀)
      (pw_one_le (le_trans Common.one_le_two hJ) _)) hkl hkv hBc window
    (distance_congr (.eqRefl _) (headed_value_form _ κa d lam Hp Hm) (.eqRefl _) (.eqRefl _) agree)
    lamPos lamLower headPos headNeg
    (zero_free_centre_model K rb κ f r0 Ru Wu Rt Wt c μ d e F e₀ F₀ M J he hF he₀ hF₀ hJ hc far far0
      bnd hκ hWu hWt farU1 farT1 far1)
    weightPos weightLower explicitPart

/-- **The one-sided bound at a real point of `[1/2, 1)`**, `f = naturalPoint Q`:
`re Σ_u(c) ≤ re Σ_t(c) + (E₁·ld/ll + N/(e·J^(d+1)) + Kn·m₁ + kn·m₂ + 2·m₂/Q + Bm)·Q`, with
`e₀ = 1`, `F₀ = 2` in `N`: the separation of the centre from `r0` is the hypothesis `lx`
(`|c − r0| ≥ 1/2`) of the real point. -/
theorem zero_free_centre_upper_real (W K rb κ Q r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F M J E1n E1d ll ld Bmn Bmd Kn kn m₁ m₂ : PTm n)
    -- the continuation
    (window : Γ ⊢[PRAAx] sign (fstT W))
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (qsub
        (qmul (evaluate (zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d)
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
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds K κ Ru Wu Rt Wt M)
    -- the dictionary
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean (naturalPoint Q) (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] reducedFrom Wu Ru (qnegative (reciprocal (naturalPoint Q))) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] reducedFrom Wt Rt (reciprocal (naturalPoint Q)) r0 (length Rt))
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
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
      (upperNum E1n E1d ll ld Bmn Bmd (centreNum Ru Rt e F one two M) ((e*one)*pw J (succ d)) Q
        ((Kn*m₁+kn*m₂)*Q+two*m₂) Q)
      (upperDen E1d ll Bmd ((e*one)*pw J (succ d)) one Q) :=
  zero_free_centre_upper (W := W) (K := K) (rb := rb) (κ := κ) (f := naturalPoint Q) (r0 := r0)
    (Ru := Ru) (Wu := Wu) (Rt := Rt) (Wt := Wt) (c := c) (μ := μ) (d := d) (κa := κa) (lam := lam)
    (Hp := Hp) (Hm := Hm) (e := e) (F := F) (e₀ := one) (F₀ := two) (M := M) (J := J) (E1n := E1n)
    (E1d := E1d) (ll := ll) (ld := ld) (Bmn := Bmn) (Bmd := Bmd) (kl := one) (kv := Q)
    (Bcn := (Kn*m₁+kn*m₂)*Q+two*m₂) (Bcd := Q)
    (window := window) (agree := agree) (hE1 := hE1) (headPos := headPos) (headNeg := headNeg)
    (hBm := hBm) (hll := hll) (hld := hld) (lamPos := lamPos) (lamLower := lamLower)
    (he := he) (hF := hF) (he₀ := le_refl one) (hF₀ := Common.one_le_two) (hJ := hJ) (hc := hc)
    (far := far) (far0 := lx)
    (bnd := bnd) (hκ := hκ) (hWu := hWu) (hWt := hWt) (farU1 := farU1) (farT1 := farT1)
    (far1 := far1) (hkl := le_refl one) (hkv := hQ) (hBc := hQ)
    (explicitPart := ReferenceModelReal.regular_bounded K (qsub rb r0) κ Q (qsub c r0) Kn kn m₁ m₂
      hQ hm₁ hm₂ lx l1 lb hK hκb)
    (weightPos := ReferenceModelReal.factor_positive Q (qsub c r0) m₂ hQ hm₂ (qsub_canonical c r0)
      px lx p1 l1)
    (weightLower := ReferenceModelReal.factor_lower Q (qsub c r0) m₂ hQ hm₂ (qsub_canonical c r0)
      px lx p1 l1)

#print axioms zero_free_bounds_of_apart
#print axioms zero_free_centre_model
#print axioms zero_free_centre_upper
#print axioms zero_free_centre_upper_real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelCentre
