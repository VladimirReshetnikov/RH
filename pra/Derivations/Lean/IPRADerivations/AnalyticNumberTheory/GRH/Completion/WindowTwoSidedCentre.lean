import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowTwoSidedAbstract
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowTwoSidedMargin

/-!
# The upper bound of the window at the centre of a germ of the headed model, and at a real mesh point

Notation of `PositivityBoundCentre`: `Gc = polarChart K rb q0 r0 Ru Wu Rt Wt c μ d` the chart of
the pole sum at the centre `c`, `Ha = scaled (anchorGerm κa d) lam` the anchor germ, `Hp`, `Hm` the
values of the two halves of the head, `C = regular K (rb − r0) κ f (c − r0)`,
`k = factor f (c − r0)`, `A = polarRadius Ru Rt F Mw`. The agreement `agree` is taken in exactly
the shape of `PositivityBoundCentre.centre_upper` and `VerticalCentreBound.centre_two_sided`
(the conclusion of `HeadGermCentre.headed_centre`).

## Results

* `centre_window_upper`: **`|W| ≤ E₁ + Λ·(A/(e·J^(d+1)) + Bc + ku·(Bu + Bt) + Bp + Bm)`** from
  `agree`, `|lam| ≤ Λ`, `|Hp| ≤ Bp`, `|Hm| ≤ Bm`, `|C| ≤ Bc`, `|k| ≤ ku`, `|Σ_u(c)| ≤ Bu`,
  `|Σ_t(c)| ≤ Bt`, the germ and the dictionary (`WindowTwoSidedAbstract.window_upper` with
  `PositivityBoundCentre.chart_centre_model`, `headed_value_form`). Against `centre_upper` the
  four sign hypotheses and the two lower bounds are dropped; the upper bounds `Λ`, `ku`, `Bp` and
  the two-sided bound `Bu` are added;
* `centre_window_upper_paid`: under the payment (p2) `polarRadius ≤ e·J^(d+1)` of
  `SegmentContinuationConstant`, **`|W| ≤ E₁ + Λ·(1 + Bc + ku·(Bu + Bt) + Bp + Bm)`**: the bound no
  longer contains `e/F`, `Mw`, the lengths of the root lists or the degree;
* `untwisted_transport`: a bound of the root sum of the untwisted list of the family at a point
  `z` is a bound of the root sum of the model's list `Ru` at the centre `c`, from the two
  identifications `Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)` and
  `c ≐ z` (those of `SegmentPositivityStage.stage_of_model`);
* `window_upper_at_foot`: **the upper bound of the window at a centre that is a point `j ≤ Nm` of
  the real mesh**, with `Bu = (8·M^N·D·2·4^(Gn+1) + a)/a` from the margin of the real segment
  (`WindowTwoSidedMargin.real_segment_untwisted_explicit`): the continuation has its own terms,
  the mesh the datum `y`.

## The constant of `window_upper_at_foot`

    `E₁ + Λ·(1 + Bc + ku·(Bu + Bt) + Bp + Bm)`,   `Bu = 8·M^N·D·2·4^(Gn+1)/a + 1`,

`M = charCap q J`, `N = count q + 1`, `a/D` the start margin, `Gn` the constant of the one-sided
bound of the real segment. It is fixed AFTER `Gn` and BEFORE anything of a vertical path; it
contains no root count, no `Mw`, no separation of the centre from the roots, no degree and no
precision beyond `E₁`.

Not proved here (named hypotheses): `agree`; `|lam| ≤ Λ`; the bounds `Bp`, `Bm` of the two halves
of the head; the germ (`far`, `bnd`) and the dictionary; `|C| ≤ Bc`, `|k| ≤ ku` (suppliers on the
real mesh: `ExplicitPartMesh.mesh_regular_bounded`, `mesh_weight_upper`); `|Σ_t(c)| ≤ Bt` (the
twist choice); the payment (p2); the identifications `eRu`, `ez`; all hypotheses of
`RealSegmentCut.real_segment_margin_explicit`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate qmul qzero canonical positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open AnchorGermTable (anchorGerm)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarChart)
open FarRightConcat (root_sum_congr)
open FarRightSums (untwistedRoots)
open MarginStepClosedForm (closedNum closedDen)
open MarginFamilyPropagation (transferNum transferDen)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable)
open RealSegmentMesh (meshPoint)
open RealSegmentMargin (closeNum positivitySchema)
open PositivityBoundCentre (headed_value_form chart_centre_model)
open WindowTwoSidedAbstract (window_upper capNum capDen)
open WindowTwoSidedMargin (real_segment_untwisted_explicit)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The upper bound of the window at the centre of a germ of the headed model.**
`|W| ≤ E₁ + Λ·(A/(e·J^(d+1)) + Bc + ku·(Bu + Bt) + Bp + Bm)`. -/
theorem centre_window_upper (W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J E1n E1d Λn Λd Bpn Bpd Bmn Bmd kun kud Bcn Bcd Bun Bud Btn Btd : PTm n)
    -- the continuation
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
    (hΛ : Γ ⊢[PRAAx] le one Λd) (lamUpper : Γ ⊢[PRAAx] bounded lam Λn Λd)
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
    (hku : Γ ⊢[PRAAx] le one kud) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bcn Bcd)
    (weightUpper : Γ ⊢[PRAAx] bounded (ReferenceModelAlgebra.factor f (qsub c r0)) kun kud)
    -- the two root sums at the centre
    (hBu : Γ ⊢[PRAAx] le one Bud) (hBt : Γ ⊢[PRAAx] le one Btd)
    (untwisted : Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) c) Bun Bud)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] bounded W
      (capNum E1n E1d Λn Λd Bpn Bpd Bmn Bmd (polarRadius Ru Rt F Mw) (e*pw J (succ d)) kun kud
        Bcn Bcd Bun Bud Btn Btd)
      (capDen E1d Λd Bpd Bmd (e*pw J (succ d)) kud Bcd Bud Btd) :=
  window_upper W (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) qzero) Hp Hm lam
    (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
    (ReferenceModelAlgebra.factor f (qsub c r0)) (rootSum Ru (length Ru) c)
    (rootSum Rt (length Rt) c) E1n E1d Λn Λd Bpn Bpd Bmn Bmd (polarRadius Ru Rt F Mw)
    (e*pw J (succ d)) kun kud Bcn Bcd Bun Bud Btn Btd hE1 hΛ hBp hBm
    (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)) hku hBc hBu hBt
    (distance_congr (.eqRefl _) (headed_value_form _ κa d lam Hp Hm) (.eqRefl _) (.eqRefl _) agree)
    lamUpper headPos headNeg
    (chart_centre_model K rb q0 κ f r0 Ru Wu Rt Wt c μ d e F Mw J he hF hJ hc far bnd hq0 hκ hWu
      hWt farU0 farU1 farT0 farT1 far1)
    weightUpper explicitPart untwisted twisted

/-- **The upper bound of the window with the truncation error of the chart paid by the degree.**
Under (p2) `polarRadius ≤ e·J^(d+1)`: `|W| ≤ E₁ + Λ·(1 + Bc + ku·(Bu + Bt) + Bp + Bm)`. -/
theorem centre_window_upper_paid (W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J E1n E1d Λn Λd Bpn Bpd Bmn Bmd kun kud Bcn Bcd Bun Bud Btn Btd : PTm n)
    -- the continuation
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
    (hΛ : Γ ⊢[PRAAx] le one Λd) (lamUpper : Γ ⊢[PRAAx] bounded lam Λn Λd)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    (pay2 : Γ ⊢[PRAAx] le (polarRadius Ru Rt F Mw) (e*pw J (succ d)))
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
    (hku : Γ ⊢[PRAAx] le one kud) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bcn Bcd)
    (weightUpper : Γ ⊢[PRAAx] bounded (ReferenceModelAlgebra.factor f (qsub c r0)) kun kud)
    -- the two root sums at the centre
    (hBu : Γ ⊢[PRAAx] le one Bud) (hBt : Γ ⊢[PRAAx] le one Btd)
    (untwisted : Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) c) Bun Bud)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd) :
    Γ ⊢[PRAAx] bounded W
      (capNum E1n E1d Λn Λd Bpn Bpd Bmn Bmd one one kun kud Bcn Bcd Bun Bud Btn Btd)
      (capDen E1d Λd Bpd Bmd one kud Bcd Bud Btd) :=
  have hden : Γ ⊢[PRAAx] le one (e*pw J (succ d)) :=
    positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)
  window_upper W (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) qzero) Hp Hm lam
    (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0))
    (ReferenceModelAlgebra.factor f (qsub c r0)) (rootSum Ru (length Ru) c)
    (rootSum Rt (length Rt) c) E1n E1d Λn Λd Bpn Bpd Bmn Bmd one one kun kud Bcn Bcd Bun Bud Btn
    Btd hE1 hΛ hBp hBm (le_refl one) hku hBc hBu hBt
    (distance_congr (.eqRefl _) (headed_value_form _ κa d lam Hp Hm) (.eqRefl _) (.eqRefl _) agree)
    lamUpper headPos headNeg
    (distance_radius_mono _ _ _ _ one one hden (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm pay2)
      (chart_centre_model K rb q0 κ f r0 Ru Wu Rt Wt c μ d e F Mw J he hF hJ hc far bnd hq0 hκ hWu
        hWt farU0 farU1 farT0 farT1 far1))
    weightUpper explicitPart untwisted twisted

/-- **Transport of a bound of the untwisted root sum to the list and the centre of the model.** -/
theorem untwisted_transport {Ru c z q J k kp Bn Bd : PTm n}
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
    (ez : Γ ⊢[PRAAx] c ≐ z)
    (h : Γ ⊢[PRAAx] bounded
      (rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))) z) Bn Bd) :
    Γ ⊢[PRAAx] bounded (rootSum Ru (length Ru) c) Bn Bd :=
  bound_congr (root_sum_congr eRu (congrFst eRu) ez).eqSymm (.eqRefl _) (.eqRefl _) h

/-- **The upper bound of the window at a point of the real mesh**, the two-sided bound of the
untwisted root sum taken from the margin of the real segment:
`|W| ≤ E₁ + Λ·(1 + Bc + ku·(Bu + Bt) + Bp + Bm)`, `Bu = (8·M^N·D·2·4^(Gn+1) + a)/a`. -/
theorem window_upper_at_foot (W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm : PTm n)
    (e F Mw J E1n E1d Λn Λd Bpn Bpd Bmn Bmd kun kud Bcn Bcd Btn Btd : PTm n)
    (q Jm k kp a D Gn B Ek S a0 : PTm 1) (Nm y j t : PTm n)
    -- the continuation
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
    (hΛ : Γ ⊢[PRAAx] le one Λd) (lamUpper : Γ ⊢[PRAAx] bounded lam Λn Λd)
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt Mw)
    (pay2 : Γ ⊢[PRAAx] le (polarRadius Ru Rt F Mw) (e*pw J (succ d)))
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
    (hku : Γ ⊢[PRAAx] le one kud) (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bcn Bcd)
    (weightUpper : Γ ⊢[PRAAx] bounded (ReferenceModelAlgebra.factor f (qsub c r0)) kun kud)
    -- the twisted root sum at the centre
    (hBt : Γ ⊢[PRAAx] le one Btd)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Btn Btd)
    -- the identifications with the real mesh
    (eRu : Γ ⊢[PRAAx] Ru ≐ append (untwistedRoots (inst1 q y) (inst1 Jm y) (inst1 k y))
      (PrincipalTaylorSplit.roots (inst1 q y) (inst1 Jm y) (inst1 kp y)))
    (ez : Γ ⊢[PRAAx] c ≐ inst2 (meshPoint Jm S a0) j y)
    -- the real segment (the hypotheses of `real_segment_margin_explicit`)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q y ≐ succ (pred (inst1 q y)))
    (hk : Γ ⊢[PRAAx] le (num 550) (inst1 k y))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status (inst1 q y) (inst1 Jm y) (inst1 kp y) ≐ one)
    (hD : Γ ⊢[PRAAx] le one (inst1 D y))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek y)) (hB : Γ ⊢[PRAAx] le one (inst1 B y))
    (ha : Γ ⊢[PRAAx] le one (inst1 a y))
    (eS : Γ ⊢[PRAAx] inst1 S y ≐ two*(t*succ (inst1 Gn y)))
    (ht : Γ ⊢[PRAAx] le
      (num 512*(pw (charCap (inst1 q y) (inst1 Jm y)) (succ (count (inst1 q y)))*inst1 D y*
        pw two (two*succ (inst1 Gn y)))) t)
    (hNmS : Γ ⊢[PRAAx] le Nm (inst1 S y))
    (cut : Γ ⊢[PRAAx] le (inst1 S y+two*Nm) (two*inst1 a0 y))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 y) (num 4*inst1 S y))
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q y) (inst1 Jm y) (inst1 k y) (inst1 kp y))
        (inst2 (meshPoint Jm S a0) zero y)) (inst1 a y) (inst1 D y))
    (hEk1 : Γ ⊢[PRAAx] le (inst1 Ek y) (unit (succ (inst1 k y))))
    (hEk2 : Γ ⊢[PRAAx] le (inst1 Ek y) (unit (succ (inst1 kp y))))
    (hBfloor : Γ ⊢[PRAAx] le
      (inst1 D y*(two*pw two (two*succ (inst1 Gn y)))*
        pw (charCap (inst1 q y) (inst1 Jm y)) (count (inst1 q y)))
      (inst1 B y))
    (small : Γ ⊢[PRAAx] le (two*inst1 B y) (inst1 Ek y))
    (hEkN : Γ ⊢[PRAAx] le (succ (count (inst1 q y))*inst1 (closeNum (num 8) q Jm B) y)
      (inst1 Ek y))
    (pos : Γ ⊢[PRAAx] positivitySchema (meshPoint Jm S a0)
      (closedNum a D (transferNum (succ (count q)) one S (closeNum (num 8) q Jm B) Ek Gn S)
        (transferDen S Ek S) (num 8) one S (pw (charCap q Jm) (succ (count q))))
      (closedDen D (transferDen S Ek S) S) q Jm k kp (radiusPoint one (inst1 S y)) (inst1 Gn y)
      (inst1 S y) Nm y) :
    Γ ⊢[PRAAx] bounded W
      (capNum E1n E1d Λn Λd Bpn Bpd Bmn Bmd one one kun kud Bcn Bcd
        (num 8*pw (charCap (inst1 q y) (inst1 Jm y)) (succ (count (inst1 q y)))*
          (inst1 D y*(two*pw two (two*succ (inst1 Gn y))))+inst1 a y)
        (inst1 a y) Btn Btd)
      (capDen E1d Λd Bpd Bmd one kud Bcd (inst1 a y) Btd) :=
  centre_window_upper_paid W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam Hp Hm e F Mw J E1n E1d Λn Λd
    Bpn Bpd Bmn Bmd kun kud Bcn Bcd _ (inst1 a y) Btn Btd agree hE1 hBp hBm headPos headNeg hΛ
    lamUpper he hF hJ hc far bnd pay2 hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hku hBc
    explicitPart weightUpper ha hBt
    (untwisted_transport eRu ez
      (real_segment_untwisted_explicit q Jm k kp a D Gn B Ek S a0 Nm y j t hj hq hk hsp hD hEk hB
        ha eS ht hNmS cut hr start hEk1 hEk2 hBfloor small hEkN pos))
    twisted

#print axioms centre_window_upper
#print axioms centre_window_upper_paid
#print axioms untwisted_transport
#print axioms window_upper_at_foot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowTwoSidedCentre
