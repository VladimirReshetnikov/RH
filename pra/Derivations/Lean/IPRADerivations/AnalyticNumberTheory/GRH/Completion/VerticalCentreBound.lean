import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalBoundAbstract

/-!
# The two-sided bound of the untwisted root sum at a centre off the real axis

## The reference argument

`Lib/Analytic/Landau.lean`, lines 217–256 (`IsPolar.landau`): the transform of a nonnegative measure
is dominated off the real axis by its value on the axis, so the continued function has no pole off
the axis either. `PositivityBoundCentre.centre_upper` is the finite form on the real axis: the sign
of the window value gives a bound of `re Σ_u(c)` from one side. Off the axis there is no sign; this
module is the counterpart with a bound of the modulus of the window in place of the sign.

## Notation (that of `PositivityBoundCentre`)

`Gc = polarChart K rb q0 r0 Ru Wu Rt Wt c μ d` the chart of the pole sum at the centre `c`,
`Ha = scaled (anchorGerm κa d) lam` the anchor germ, `0 = qmul (radiusPoint 1 8) qzero` the code of
the centre, `W` the window value, `Hp`, `Hm` the values of the two halves of the head,
`C = regular K (rb − r0) κ f (c − r0)`, `k = factor f (c − r0)`, `Σ_u = rootSum Ru`,
`Σ_t = rootSum Rt`, `A = polarRadius Ru Rt F Mw`, `E₂ = A/(e·J^(d+1))`.

## Results (arbitrary terms, arbitrary context, `c` an arbitrary canonical Gaussian rational)

* `root_sum_canonical`: `rootSum R N z` is canonical (it is a finite Gaussian sum);
* `two_sided_den_positive`: `1 ≤ twoSidedDen …` from the positivity of its nine factors;
* `centre_two_sided`: **from `|W| ≤ Bw`, the agreement
  `|W − (Gc(0)·Ha(0) − (Hp − Hm)·Ha(0))| ≤ E₁` (the shape of `HeadGermCentre.headed_centre` and of
  `centre_upper`), `|lam| ≥ ll/ld`, `|Hp| ≤ Bp`, `|Hm| ≤ Bm`, `|C| ≤ Bc`, `|k| ≥ kl/kv`,
  `|Σ_t(c)| ≤ Bt`:**

      `|Σ_u(c)| ≤ Bt + (A/(e·J^(d+1)) + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`

  as `bounded (rootSum Ru (length Ru) c) (twoSidedNum …) (twoSidedDen …)`
  (`VerticalBoundAbstract.twoSidedNum`, `twoSidedDen` with `E₂ = A/(e·J^(d+1))`);
* `centre_two_sided_den`: the denominator of that bound is positive.

## Against `centre_upper`

Dropped (every hypothesis on a sign or on reality): `window : sign (fstT W)`,
`headPos : sign (fstT Hp)`, `lamPos : positive lam`, `weightPos : positive (factor f (c − r0))`.
Added (upper bounds where a sign sufficed): `window : bounded W Bwn Bwd` with `1 ≤ Bwd`,
`headPos : bounded Hp Bpn Bpd` with `1 ≤ Bpd`,
`twisted : bounded (rootSum Rt (length Rt) c) Btn Btd` with `1 ≤ Btd`. Unchanged: the agreement,
`lamLower`, `headNeg`, the germ (`he`, `hF`, `hJ`, `hc`, `far`, `bnd`), the dictionary (`hq0`,
`hκ`, `hWu`, `hWt`, `farU0`, `farU1`, `farT0`, `farT1`, `far1`), `explicitPart`, `weightLower`.
The steps of `centre_upper` that are reused are modulus statements: `anchor_centre_value`,
`headed_value_form` (equations of terms) and `chart_centre_model` (no hypothesis on the position
of `c` beyond `far`, `far1`).

Not proved here (explicit hypotheses): all of the above. In particular the bound `Bw` of the
window off the axis, the agreement off the axis, the lower bound of the anchor scalar off the axis,
the bounds of the two halves of the head, and the bound `Bt` of the twisted root sum are inputs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCentreBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul qzero canonical positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open AnchorGermTable (anchorGerm)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarChart)
open PositivityBoundCentre (headed_value_form chart_centre_model)
open VerticalBoundAbstract (window_two_sided twoSidedNum twoSidedDen differenceDen germDen innerDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The root sum is canonical** (a finite Gaussian sum). -/
theorem root_sum_canonical (R N z : PTm n) : Γ ⊢[PRAAx] canonical (rootSum R N z) :=
  GaussianRationalFiniteSum.sum_canonical GaussianRationalRootLogDerivative.rootBody N (pairT R z)

/-- The denominator of the two-sided bound is positive. -/
theorem two_sided_den_positive (Bwd E1d ll Bpd Bmd E2d kl Bcd Btd : PTm n)
    (hBw : Γ ⊢[PRAAx] le one Bwd) (hE1 : Γ ⊢[PRAAx] le one E1d) (hll : Γ ⊢[PRAAx] le one ll)
    (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd) (hE2 : Γ ⊢[PRAAx] le one E2d)
    (hkl : Γ ⊢[PRAAx] le one kl) (hBc : Γ ⊢[PRAAx] le one Bcd) (hBt : Γ ⊢[PRAAx] le one Btd) :
    Γ ⊢[PRAAx] le one (twoSidedDen Bwd E1d ll Bpd Bmd E2d kl Bcd Btd) :=
  have hXd : Γ ⊢[PRAAx] le one (germDen (innerDen Bwd E1d ll) Bpd Bmd) :=
    positive_product _ _ (positive_product _ _
      (positive_product _ _ (positive_product _ _ hBw hE1) hll) hBp) hBm
  positive_product _ _ hBt
    (positive_product _ _ (positive_product _ _ (positive_product _ _ hE2 hXd) hBc) hkl)

/-- **The two-sided bound of the untwisted root sum at a centre of a germ of the headed model**,
for an arbitrary canonical Gaussian rational centre `c`:
`|Σ_u(c)| ≤ Bt + (A/(e·J^(d+1)) + (Bw + E₁)·ld/ll + Bp + Bm + Bc)·kv/kl`. -/
theorem centre_two_sided (W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm n)
    -- the continuation
    (hBw : Γ ⊢[PRAAx] le one Bwd)
    (window : Γ ⊢[PRAAx] bounded W Bwn Bwd)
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
    (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd)
    (headPos : Γ ⊢[PRAAx] bounded Hp Bpn Bpd) (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    -- the anchor value
    (hll : Γ ⊢[PRAAx] le one ll) (hld : Γ ⊢[PRAAx] le one ld)
    (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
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
    (weightLower : Γ ⊢[PRAAx] lower (ReferenceModelAlgebra.factor f (qsub c r0)) kl kv)
    -- the twisted root sum at the centre
    (hBt : Γ ⊢[PRAAx] le one Btd)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) c)
      (twoSidedNum Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd (polarRadius Ru Rt F Mw)
        (e*pw J (succ d)) kl kv Bcn Bcd Btn Btd)
      (twoSidedDen Bwd E1d ll Bpd Bmd (e*pw J (succ d)) kl Bcd Btd) :=
  window_two_sided W (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) qzero) Hp Hm lam
    (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
    (ReferenceModelAlgebra.factor f (qsub c r0)) (rootSum Ru (length Ru) c)
    (rootSum Rt (length Rt) c) Bwn Bwd E1n E1d ll ld Bpn Bpd Bmn Bmd (polarRadius Ru Rt F Mw)
    (e*pw J (succ d)) kl kv Bcn Bcd Btn Btd hBw hE1 hll hld hBp hBm
    (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)) hkl hkv hBc hBt
    (root_sum_canonical Ru (length Ru) c) window
    (distance_congr (.eqRefl _) (headed_value_form _ κa d lam Hp Hm) (.eqRefl _) (.eqRefl _) agree)
    lamLower headPos headNeg
    (chart_centre_model K rb q0 κ f r0 Ru Wu Rt Wt c μ d e F Mw J he hF hJ hc far bnd hq0 hκ hWu
      hWt farU0 farU1 farT0 farT1 far1)
    weightLower explicitPart twisted

/-- The denominator of the bound of `centre_two_sided` is positive. -/
theorem centre_two_sided_den (Bwd E1d ll Bpd Bmd e J d kl Bcd Btd : PTm n)
    (hBw : Γ ⊢[PRAAx] le one Bwd) (hE1 : Γ ⊢[PRAAx] le one E1d) (hll : Γ ⊢[PRAAx] le one ll)
    (hBp : Γ ⊢[PRAAx] le one Bpd) (hBm : Γ ⊢[PRAAx] le one Bmd) (he : Γ ⊢[PRAAx] le one e)
    (hJ : Γ ⊢[PRAAx] le two J) (hkl : Γ ⊢[PRAAx] le one kl) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (hBt : Γ ⊢[PRAAx] le one Btd) :
    Γ ⊢[PRAAx] le one (twoSidedDen Bwd E1d ll Bpd Bmd (e*pw J (succ d)) kl Bcd Btd) :=
  two_sided_den_positive Bwd E1d ll Bpd Bmd (e*pw J (succ d)) kl Bcd Btd hBw hE1 hll hBp hBm
    (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)) hkl hBc hBt

#print axioms root_sum_canonical
#print axioms two_sided_den_positive
#print axioms centre_two_sided
#print axioms centre_two_sided_den

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalCentreBound
