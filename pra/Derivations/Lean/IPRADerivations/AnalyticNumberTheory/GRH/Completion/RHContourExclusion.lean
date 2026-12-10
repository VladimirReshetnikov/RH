import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardExclusion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinNonvanishing

/-!
# The exclusion of a crossed root from the contour pole test on the report rectangle

`RHRootGuardExclusion.RootExclusion Γ n₀ y q` is the derivation of `⊥` in the context
`rootContext Γ n₀ y q` of a root `r = entry (roots n₀ y q) i` (`i = var 0`) of the principal split
with crossing bit one on the report rectangle and real part greater than `1/2 + 1/(16 T)`. This
module derives it from the contour pole test `RHContourCount.entry_pole_contradiction`, with the
rectangle of the test equal to the report rectangle and the first list equal to the root list of
the principal split.

Notation, under the binder of the root index (terms over `n + 1` variables):
`J = anchorJ y q`, `S = meshS n₀ y q`, `X = leftX n₀ y q`, `U = heightU n₀ y q` (the chart anchor,
the mesh denominator, the left mark and the height mark of the report rectangle
`[X/S, 2] × [−U/S, U/S]`, shifted), `R = rootList n₀ y q` (the principal root list, shifted),
`r = theRoot n₀ y q = entry R i`, and `A = reportMesh n₀ y q F Rt = jointMesh F R Rt`.

Proved, for `100 ≤ n₀` and `1 ≤ q` in `Γ` where stated:

* `root_right`, `root_hit`, `root_live`, `of_outer`: the three formulas of `rootContext` and the
  transport of a derivation over the shifted outer context.
* `count_positive_of_root`: in `rootContext Γ n₀ y q`, `1 ≤ crossingCount J S X U R`.
* `rect_in_context`: in `rootContext Γ n₀ y q`, `1 ≤ S` and `U ≤ S · (J + 1)`.
* `principal_off_sides`, `root_list_off_sides`: no entry of the principal root list lies on a side
  line of the report rectangle (`offSides`), in `Γ` and in `rootContext Γ n₀ y q`.
* `exclusion_of_contour`: `RootExclusion Γ n₀ y q` from the hypotheses below.

Not proved: the hypotheses of `exclusion_of_contour`, each a derivation in `rootContext Γ n₀ y q`
for terms `Rt F H Q N t z T Pw d Ld M K e₂ ε D δ` over `n + 1` variables (they may depend on the
root index):

* the twist: `none : crossingCount J S X U Rt = 0` and `offT : offSides J S X U Rt` for the second
  list `Rt`;
* the caps `capsU : capped J S U R H Q`, `capsT : capped J S U Rt H Q`;
* the costs `1 ≤ F`, `1 ≤ T`, `minDegree H Q (perimeterBound (J + 1)) 1 T ≤ N`,
  `minMesh N (perimeterBound (J + 1)) 1 T ≤ F`, `36 T ≤ F`, `30 T ≤ 2 ^ t`;
* the window table `Pw`: `length Pw = d + 1`, `1 ≤ Ld`, the disk cap `diskCap Pw (2 Ld) 1 M 1`, the
  bound `K/(A S)` of the base point, `2 ≤ Ld · A · S`, `K + W + Hh ≤ Ld · A · S` and the payment
  `Hh · W · 16 M · T ≤ e₂ · A S · (Ld · A S)²` (`W`, `Hh` the numbers of cells of the sides);
* the node agreement (the input from the `L`-function side): `bottom`, `top`, `right`, `left`,
  `|(Σ_i 1/(z − R_i) − Σ_i 1/(z − Rt_i)) − Pw(z)| ≤ ε/D` at the nodes `z` of the four sides, with
  `1 ≤ D`;
* the perimeter payment `ε · 2 ((2S − X) + 2U) · T ≤ δ · D · S` and the budget
  `5 · length R + 5 · length Rt + δ + e₂ < 6 T`.

The model row at this point is `Σ_i 1/(z − R_i) − Σ_i 1/(z − Rt_i)` with `R` the root list of the
principal split at the modulus `q` only (see `RHContour` for the consequence).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourExclusion

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (bounded)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open FinitePolePilotChain (diskCap)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedHorizontalContourGeometry (centered rowCount)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (strictInterior)
open RetainedPrincipalMarkedResidue (principal_marked_geometry)
open RetainedRectangleRootSelection (crossingBit crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRoots (offSides capped)
open ContourJoinTwoLists (jointMesh leftOn widthOn heightOn)
open ContourJoinAgreement (pointwiseH pointwiseV)
open ContourJoinNonvanishing (subst_offSides)
open RHRootGuardExclusion (roots rectS rectX rectU rootContext RootExclusion rect_geometry
  root_interior)
open RHContourCount (count_positive_of_entry off_sides_of_strict entry_pole_contradiction)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The terms of the report rectangle under the binder of the root index -/

/-- The chart anchor `J` of the report stage, shifted. -/
abbrev anchorJ (y q : PTm n) : PTm (n+1) := Syn.shift (reportJT q y)

/-- The mesh denominator `S` of the report rectangle, shifted. -/
abbrev meshS (n₀ y q : PTm n) : PTm (n+1) := Syn.shift (rectS n₀ y q)

/-- The left mark `X` of the report rectangle, shifted. -/
abbrev leftX (n₀ y q : PTm n) : PTm (n+1) := Syn.shift (rectX n₀ y q)

/-- The height mark `U` of the report rectangle, shifted. -/
abbrev heightU (n₀ y q : PTm n) : PTm (n+1) := Syn.shift (rectU n₀ y q)

/-- The root list of the principal split, shifted. -/
abbrev rootList (n₀ y q : PTm n) : PTm (n+1) := Syn.shift (roots n₀ y q)

/-- The root of the exclusion context: the entry `var 0` of the principal root list. -/
abbrev theRoot (n₀ y q : PTm n) : PTm (n+1) := entry (rootList n₀ y q) (var 0)

/-- The joint mesh of the principal root list and a second list `Rt`. -/
abbrev reportMesh (n₀ y q : PTm n) (F Rt : PTm (n+1)) : PTm (n+1) :=
  jointMesh F (rootList n₀ y q) Rt

/-! ### The formulas of the exclusion context -/

/-- The root is to the right of the cut: `(8 T + 1) · d < 16 T · x`. -/
theorem root_right (Γ : List (Fm PTm n)) (n₀ y q : PTm n) :
    rootContext Γ n₀ y q ⊢[PRAAx]
      lt ((num 8*Syn.shift (reportLT n₀)+one)*rawDen (theRoot n₀ y q))
        ((num 16*Syn.shift (reportLT n₀))*rootAbscissa (anchorJ y q) (theRoot n₀ y q)) :=
  Prf.hyp0

/-- The crossing bit of the root on the report rectangle is one. -/
theorem root_hit (Γ : List (Fm PTm n)) (n₀ y q : PTm n) :
    rootContext Γ n₀ y q ⊢[PRAAx]
      crossingBit (anchorJ y q) (meshS n₀ y q) (leftX n₀ y q) (heightU n₀ y q) (theRoot n₀ y q) ≐
        one :=
  Prf.hyp0.wk

/-- The index of the root is below the length of the root list. -/
theorem root_live (Γ : List (Fm PTm n)) (n₀ y q : PTm n) :
    rootContext Γ n₀ y q ⊢[PRAAx] lt (var 0) (length (rootList n₀ y q)) :=
  Prf.hyp0.wk.wk

/-- A derivation over the shifted outer context holds in the exclusion context. -/
theorem of_outer (n₀ y q : PTm n) {φ : Fm PTm (n+1)} (h : Γ.map Fm.shift ⊢[PRAAx] φ) :
    rootContext Γ n₀ y q ⊢[PRAAx] φ :=
  h.wk.wk.wk

/-! ### The count and the geometry in the exclusion context -/

/-- **The crossing count of the principal root list on the report rectangle is positive.** -/
theorem count_positive_of_root (Γ : List (Fm PTm n)) (n₀ y q : PTm n) :
    rootContext Γ n₀ y q ⊢[PRAAx] le one
      (crossingCount (anchorJ y q) (meshS n₀ y q) (leftX n₀ y q) (heightU n₀ y q)
        (rootList n₀ y q)) :=
  count_positive_of_entry (anchorJ y q) (meshS n₀ y q) (leftX n₀ y q) (heightU n₀ y q)
    (rootList n₀ y q) (var 0) (root_live Γ n₀ y q) (root_hit Γ n₀ y q)

/-- The report rectangle in the exclusion context: `1 ≤ S` and `U ≤ S (J + 1)`. -/
theorem rect_in_context (n₀ y q : PTm n) (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] le one (meshS n₀ y q) ⋏
      le (heightU n₀ y q) (meshS n₀ y q*succ (anchorJ y q)) := by
  have g := rect_geometry (Γ := Γ) n₀ y q hn₀ hq
  have hU : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift (rectU n₀ y q))
      (Syn.shift (rectS n₀ y q)*succ (Syn.shift (reportJT q y))) := by
    simpa only [Syn.shift, PTm.subst_mul, ConciseIPRA.PTm.subst_succ] using
      Order.shift_le g.andE₂.andE₂
  exact of_outer n₀ y q (.andI (Order.shift_one_le g.andE₁) hU)

/-- No entry of the principal root list lies on a side line of the report rectangle. -/
theorem principal_off_sides (n₀ y q : PTm n) (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] offSides (reportJT q y) (rectS n₀ y q) (rectX n₀ y q) (rectU n₀ y q)
      (roots n₀ y q) := by
  have geometry := principal_marked_geometry q (reportJT q y) (reportLT n₀) y (reportHT y) hq
    (report_length_paid n₀ hn₀)
  exact off_sides_of_strict (reportJT q y) (rectS n₀ y q) (rectX n₀ y q) (rectU n₀ y q)
    (roots n₀ y q) geometry.andE₂.andE₂.andE₂

/-- The same in the exclusion context. -/
theorem root_list_off_sides (n₀ y q : PTm n) (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] offSides (anchorJ y q) (meshS n₀ y q) (leftX n₀ y q)
      (heightU n₀ y q) (rootList n₀ y q) := by
  have off := principal_off_sides (Γ := Γ) n₀ y q hn₀ hq
  have off' : Γ.map Fm.shift ⊢[PRAAx] offSides (Syn.shift (reportJT q y))
      (Syn.shift (rectS n₀ y q)) (Syn.shift (rectX n₀ y q)) (Syn.shift (rectU n₀ y q))
      (Syn.shift (roots n₀ y q)) := by
    simpa only [Syn.shift, Fm.shift, subst_offSides] using off.shift
  exact of_outer n₀ y q off'

/-! ### The exclusion -/

/-- **The exclusion of a crossed root to the right of the cut, from the contour pole test on the
report rectangle.** The first list of the test is the root list of the principal split; the second
list `Rt` has no entry in the closed report rectangle. -/
theorem exclusion_of_contour (n₀ y q : PTm n)
    (Rt F H Q N t z T Pw d Ld M K e₂ ε D δ : PTm (n+1))
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hF : rootContext Γ n₀ y q ⊢[PRAAx] le one F) (hT : rootContext Γ n₀ y q ⊢[PRAAx] le one T)
    (none : rootContext Γ n₀ y q ⊢[PRAAx]
      crossingCount (anchorJ y q) (meshS n₀ y q) (leftX n₀ y q) (heightU n₀ y q) Rt ≐ zero)
    (offT : rootContext Γ n₀ y q ⊢[PRAAx]
      offSides (anchorJ y q) (meshS n₀ y q) (leftX n₀ y q) (heightU n₀ y q) Rt)
    (capsU : rootContext Γ n₀ y q ⊢[PRAAx]
      capped (anchorJ y q) (meshS n₀ y q) (heightU n₀ y q) (rootList n₀ y q) H Q)
    (capsT : rootContext Γ n₀ y q ⊢[PRAAx]
      capped (anchorJ y q) (meshS n₀ y q) (heightU n₀ y q) Rt H Q)
    (hN : rootContext Γ n₀ y q ⊢[PRAAx]
      le (minDegree H Q (perimeterBound (succ (anchorJ y q))) one T) N)
    (hM : rootContext Γ n₀ y q ⊢[PRAAx]
      le (minMesh N (perimeterBound (succ (anchorJ y q))) one T) F)
    (hm : rootContext Γ n₀ y q ⊢[PRAAx] le (num 36*T) F)
    (hp : rootContext Γ n₀ y q ⊢[PRAAx] le (num 30*T) (unit t))
    (hP : rootContext Γ n₀ y q ⊢[PRAAx] length Pw ≐ succ d)
    (hLd : rootContext Γ n₀ y q ⊢[PRAAx] le one Ld)
    (cap : rootContext Γ n₀ y q ⊢[PRAAx] diskCap Pw (two*Ld) one M one)
    (hc : rootContext Γ n₀ y q ⊢[PRAAx]
      bounded (centered (anchorJ y q) (leftOn (reportMesh n₀ y q F Rt) (leftX n₀ y q))
        (reportMesh n₀ y q F Rt*meshS n₀ y q) zero (reportMesh n₀ y q F Rt*heightU n₀ y q)) K
        (reportMesh n₀ y q F Rt*meshS n₀ y q))
    (hhalf : rootContext Γ n₀ y q ⊢[PRAAx] le two (Ld*(reportMesh n₀ y q F Rt*meshS n₀ y q)))
    (room : rootContext Γ n₀ y q ⊢[PRAAx]
      le (K+(widthOn (reportMesh n₀ y q F Rt) (meshS n₀ y q) (leftX n₀ y q)+
        heightOn (reportMesh n₀ y q F Rt) (heightU n₀ y q)))
        (Ld*(reportMesh n₀ y q F Rt*meshS n₀ y q)))
    (pay : rootContext Γ n₀ y q ⊢[PRAAx] le
      ((heightOn (reportMesh n₀ y q F Rt) (heightU n₀ y q)*
        (widthOn (reportMesh n₀ y q F Rt) (meshS n₀ y q) (leftX n₀ y q)*(num 16*M)))*T)
      (e₂*((reportMesh n₀ y q F Rt*meshS n₀ y q)*
        ((Ld*(reportMesh n₀ y q F Rt*meshS n₀ y q))*(Ld*(reportMesh n₀ y q F Rt*meshS n₀ y q))))))
    (hD : rootContext Γ n₀ y q ⊢[PRAAx] le one D)
    (bottom : rootContext Γ n₀ y q ⊢[PRAAx]
      pointwiseH (anchorJ y q) (reportMesh n₀ y q F Rt*meshS n₀ y q)
        (reportMesh n₀ y q F Rt*heightU n₀ y q) (rootList n₀ y q) Rt Pw
        (leftOn (reportMesh n₀ y q F Rt) (leftX n₀ y q)) zero
        (widthOn (reportMesh n₀ y q F Rt) (meshS n₀ y q) (leftX n₀ y q)) ε D)
    (top : rootContext Γ n₀ y q ⊢[PRAAx]
      pointwiseH (anchorJ y q) (reportMesh n₀ y q F Rt*meshS n₀ y q)
        (reportMesh n₀ y q F Rt*heightU n₀ y q) (rootList n₀ y q) Rt Pw
        (leftOn (reportMesh n₀ y q F Rt) (leftX n₀ y q))
        (zero+heightOn (reportMesh n₀ y q F Rt) (heightU n₀ y q))
        (widthOn (reportMesh n₀ y q F Rt) (meshS n₀ y q) (leftX n₀ y q)) ε D)
    (right : rootContext Γ n₀ y q ⊢[PRAAx]
      pointwiseV (anchorJ y q) (reportMesh n₀ y q F Rt*meshS n₀ y q)
        (reportMesh n₀ y q F Rt*heightU n₀ y q) (rootList n₀ y q) Rt Pw zero
        (leftOn (reportMesh n₀ y q F Rt) (leftX n₀ y q)+
          widthOn (reportMesh n₀ y q F Rt) (meshS n₀ y q) (leftX n₀ y q))
        (heightOn (reportMesh n₀ y q F Rt) (heightU n₀ y q)) ε D)
    (left : rootContext Γ n₀ y q ⊢[PRAAx]
      pointwiseV (anchorJ y q) (reportMesh n₀ y q F Rt*meshS n₀ y q)
        (reportMesh n₀ y q F Rt*heightU n₀ y q) (rootList n₀ y q) Rt Pw zero
        (leftOn (reportMesh n₀ y q F Rt) (leftX n₀ y q))
        (heightOn (reportMesh n₀ y q F Rt) (heightU n₀ y q)) ε D)
    (perimeter : rootContext Γ n₀ y q ⊢[PRAAx]
      le ((ε*(two*(rowCount (meshS n₀ y q) (leftX n₀ y q)+two*heightU n₀ y q)))*T)
        (δ*(D*meshS n₀ y q)))
    (budget : rootContext Γ n₀ y q ⊢[PRAAx]
      lt (num 5*length (rootList n₀ y q)+num 5*length Rt+δ+e₂) (num 6*T)) :
    RootExclusion Γ n₀ y q := by
  have g := rect_in_context (Γ := Γ) n₀ y q hn₀ hq
  exact entry_pole_contradiction (anchorJ y q) (meshS n₀ y q) (leftX n₀ y q) (heightU n₀ y q)
    (succ (anchorJ y q)) (rootList n₀ y q) Rt (var 0) (theRoot n₀ y q) F H Q N t z T Pw d Ld M K e₂
    ε D δ Fm.bot g.andE₁ g.andE₂ hF hT (root_live Γ n₀ y q) (.eqRefl _)
    (root_interior n₀ y q hn₀ hq) none (root_list_off_sides n₀ y q hn₀ hq) offT capsU capsT hN hM
    hm hp hP hLd cap hc hhalf room pay hD bottom top right left perimeter budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourExclusion
