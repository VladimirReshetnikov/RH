import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinAgreement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut

/-!
# The model row of the contour pole test against two tables

The contour pole test (`ContourJoinAgreement.contour_pole_contradiction_pointwise`) asks, at the
nodes `z` of the four sides of the rectangle, for

    `|(Σ_i 1/(z − Ru_i) − Σ_i 1/(z − Rt_i)) − Pw(z)| ≤ ε/D`     (`pointwiseH`, `pointwiseV`),

with two lists `Ru`, `Rt` of Gaussian rationals in the centred variable of the chart `J`
(`RetainedHorizontalContourGeometry.centered`). The `L`-function side speaks about the logarithmic
derivatives `C'(z)/C(z)` of coefficient tables. This module joins the two through three statements
at the nodes `z(i)`, `i < m`, of a side (`z` is any term with one more free variable, the index of
the node):

* `rootSumClose m z C R ε D`: `|C'(z)/C(z) − Σ_i 1/(z − R_i)| ≤ ε/D` at every node (for a table `C`
  and the full root list `R` of its split this is `SplitLogDerivQuotient.split_log_derivative`
  at the node);
* `tablesWindow m z Cu Ct Pw ε D`: `|(Cu'/Cu − Ct'/Ct)(z) − Pw(z)| ≤ ε/D` at every node (the
  agreement of a window polynomial with the difference of the two logarithmic derivatives);
* `modelWindow m z Ru Rt Pw ε D`: the agreement of the model row with the window at every node.

Results:

* `model_node`: at one point, `|qu − Σ_u| ≤ εu/D`, `|qt − Σ_t| ≤ εt/D` and
  `|(qu − qt) − Pw(z)| ≤ εw/D` give `|(Σ_u − Σ_t) − Pw(z)| ≤ (εu + εt + εw)/D`.
* `model_window`: the same at all nodes of a side.
* `pointwise_h`, `pointwise_v`: the hypotheses `bottom`, `top` (`pointwiseH`) and `right`, `left`
  (`pointwiseV`) of the contour pole test, at the error `εu + εt + εw`, from `rootSumClose` for
  both tables and `tablesWindow` at the nodes `nodeH`, `nodeV` of the side.

No remainder term occurs: the model row that matches the tables is the difference of the FULL root
sums of the two splits. Not proved here: the three node statements are hypotheses (`rootSumClose`
for each table and `tablesWindow`), and `1 ≤ D`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitLogDerivModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianFastValueCut (distance_difference_same)
open RetainedHorizontalContourGeometry (centered)
open ContourJoinAgreement (modelValue pointwiseH pointwiseV)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `C'(z)/C(z)` for the polynomial with coefficient list `C`. -/
abbrev logValue (C z : PTm n) : PTm n :=
  quotient (GaussianRationalHornerDerivative.evaluate C z) (evaluate C z)

/-- At one point: if `qu`, `qt` are within `εu/D`, `εt/D` of the root sums of `Ru`, `Rt` and
`qu − qt` is within `εw/D` of `Pw(z)`, the model value is within `(εu + εt + εw)/D` of `Pw(z)`. -/
theorem model_node (Ru Rt Pw z qu qt εu εt εw D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] distanceBounded qu (rootSum Ru (length Ru) z) εu D)
    (ht : Γ ⊢[PRAAx] distanceBounded qt (rootSum Rt (length Rt) z) εt D)
    (hw : Γ ⊢[PRAAx] distanceBounded (qsub qu qt) (evaluate Pw z) εw D) :
    Γ ⊢[PRAAx] distanceBounded (modelValue Ru Rt z) (evaluate Pw z) (εu+εt+εw) D :=
  distance_triangle_same _ _ _ _ _ _ hD
    (distance_symmetric _ _ _ _ hD (distance_difference_same qu qt _ _ εu εt D hD hu ht)) hw

/-! ## The nodes of a side -/

/-- `|C'(z)/C(z) − Σ_i 1/(z − R_i)| ≤ ε/D` at the nodes `z(i)`, `i < m`. -/
def rootSumClose (m : PTm n) (z : PTm (n+1)) (C R ε D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    distanceBounded (logValue (Syn.shift C) z)
      (rootSum (Syn.shift R) (length (Syn.shift R)) z) (Syn.shift ε) (Syn.shift D))

/-- `|(Cu'/Cu − Ct'/Ct)(z) − Pw(z)| ≤ ε/D` at the nodes `z(i)`, `i < m`. -/
def tablesWindow (m : PTm n) (z : PTm (n+1)) (Cu Ct Pw ε D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    distanceBounded (qsub (logValue (Syn.shift Cu) z) (logValue (Syn.shift Ct) z))
      (evaluate (Syn.shift Pw) z) (Syn.shift ε) (Syn.shift D))

/-- `|(Σ_i 1/(z − Ru_i) − Σ_i 1/(z − Rt_i)) − Pw(z)| ≤ ε/D` at the nodes `z(i)`, `i < m`. -/
def modelWindow (m : PTm n) (z : PTm (n+1)) (Ru Rt Pw ε D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    distanceBounded (modelValue (Syn.shift Ru) (Syn.shift Rt) z)
      (evaluate (Syn.shift Pw) z) (Syn.shift ε) (Syn.shift D))

/-- **The model row against the window, from the two tables.** If at the nodes of a side the
logarithmic derivatives of `Cu`, `Ct` are within `εu/D`, `εt/D` of the root sums of `Ru`, `Rt`, and
their difference is within `εw/D` of the window `Pw`, then the model row of `Ru`, `Rt` is within
`(εu + εt + εw)/D` of the window at these nodes. -/
theorem model_window (m : PTm n) (z : PTm (n+1)) (Cu Ct Ru Rt Pw εu εt εw D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] rootSumClose m z Cu Ru εu D) (ht : Γ ⊢[PRAAx] rootSumClose m z Ct Rt εt D)
    (hw : Γ ⊢[PRAAx] tablesWindow m z Cu Ct Pw εw D) :
    Γ ⊢[PRAAx] modelWindow m z Ru Rt Pw (εu+εt+εw) D := by
  refine .allI (.impI ?_)
  have nu := Prf.impE hu.allOpen.wk Prf.hyp0
  have nt := Prf.impE ht.allOpen.wk Prf.hyp0
  have nw := Prf.impE hw.allOpen.wk Prf.hyp0
  simpa only [Syn.shift, PTm.subst_add] using
    model_node _ _ _ _ _ _ _ _ _ _ (Order.shift_one_le hD).wk nu nt nw

/-- The node with index `var 0` of the horizontal side with first abscissa index `a` and ordinate
index `b`. -/
abbrev nodeH (J S U a b : PTm n) : PTm (n+1) :=
  centered (Syn.shift J) (Syn.shift a+var 0) (Syn.shift S) (Syn.shift b) (Syn.shift U)

/-- The node with index `var 0` of the vertical side with first ordinate index `a` and abscissa
index `b`. -/
abbrev nodeV (J S U a b : PTm n) : PTm (n+1) :=
  centered (Syn.shift J) (Syn.shift b) (Syn.shift S) (Syn.shift a+var 0) (Syn.shift U)

/-- **The horizontal node agreement of the contour pole test from the two tables.** -/
theorem pointwise_h (J S U Cu Ct Ru Rt Pw a b m εu εt εw D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] rootSumClose m (nodeH J S U a b) Cu Ru εu D)
    (ht : Γ ⊢[PRAAx] rootSumClose m (nodeH J S U a b) Ct Rt εt D)
    (hw : Γ ⊢[PRAAx] tablesWindow m (nodeH J S U a b) Cu Ct Pw εw D) :
    Γ ⊢[PRAAx] pointwiseH J S U Ru Rt Pw a b m (εu+εt+εw) D :=
  model_window m (nodeH J S U a b) Cu Ct Ru Rt Pw εu εt εw D hD hu ht hw

/-- **The vertical node agreement of the contour pole test from the two tables.** -/
theorem pointwise_v (J S U Cu Ct Ru Rt Pw a b m εu εt εw D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] rootSumClose m (nodeV J S U a b) Cu Ru εu D)
    (ht : Γ ⊢[PRAAx] rootSumClose m (nodeV J S U a b) Ct Rt εt D)
    (hw : Γ ⊢[PRAAx] tablesWindow m (nodeV J S U a b) Cu Ct Pw εw D) :
    Γ ⊢[PRAAx] pointwiseV J S U Ru Rt Pw a b m (εu+εt+εw) D :=
  model_window m (nodeV J S U a b) Cu Ct Ru Rt Pw εu εt εw D hD hu ht hw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitLogDerivModel
