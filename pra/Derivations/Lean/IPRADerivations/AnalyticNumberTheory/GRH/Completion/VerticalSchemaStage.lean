import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalAgreementMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalCentreStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSegmentSchema
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaApart
import IPRADerivations.Core.LogicTactics

/-!
# One mesh point: the two-sided bound from the hypotheses of the path that ends there

`VerticalAgreementCentre.two_sided_at_vertical_stage` bounds the modulus of the untwisted root sum
at the centre `ctr(T, x)` of the stage `T` of one path. Here the path runs along a mesh `c`
(`ctr = c`, step vector `μ`), the stage is the mesh index `T = i`, and the hypotheses are packed
into one formula, after removing what the margins of the product table give.

## What the margins give (`VerticalSchemaApart`)

`polarApart rb r0 Ru Rt z e F` is `factorsApart Rt z e F ⋏ factorsApart Ru z e F ⋏
|z − rb| ≥ e/F ⋏ |z − r0| ≥ e/F`. The second conjunct at every centre `c(j, x)`, `j ≤ i`, is the
formula `pathApart Ru c e F i x`; on the vertical meshes it follows from the antecedent
`allBelow … i x` of `twoSidedSchema` with the distance `1/F₀`, `F₀ = sepDen …`
(`VerticalSchemaApart.vert_path_apart`). What remains of `polarApart` is

* `restApart rb r0 Rt z e F`: `factorsApart Rt z e F ⋏ |z − rb| ≥ e/F ⋏ |z − r0| ≥ e/F`
  (the twisted list, the barrier point, the point `r0`).

The model asks ONE distance `e/F` for all four conjuncts, so the stage carries the comparison
`e/F ≤ 1/F₀` (`e·F₀ ≤ 1·F`): the distance of the model may be smaller than the one the margins
give, never larger.

## Definitions

* `vertRestBody`: `VerticalAgreementModel.vertModelStageBody` with the two `polarApart` replaced
  by `restApart` and without the step equation;
* `vertRestInputs … T P x`: `vertRestBody` at every stage `t < T`, for the demand
  `horizon D T P (t+1) x` (the shape of `vertModelInputs`);
* `verticalStage`: the conjunction of the 57 remaining hypotheses of
  `two_sided_at_vertical_stage` at `T = i` (listed in the definition), with the three schemas over
  the stages `t < i` kept as the formulas `verticalInputs`, `vertRestInputs`, `clockInputs` at
  `T = i`, and the comparison `twoSidedNum …·Dn ≤ N·twoSidedDen …` of the bound of the stage with
  the uniform bound `N/Dn`.

## Results (arbitrary terms, arbitrary context)

* `polar_of_rest`: `restApart` and `factorsApart Ru z e F` give `polarApart`;
* `model_body_of_rest`, `vert_model_inputs_of_rest`: **`vertRestInputs`, the steps of the path
  (`PoleSumStage.pathSteps μ c T x`) and `pathApart Ru c e F T x` give `vertModelInputs`**;
* `two_sided_stage_of_vertical`: **`verticalStage` at the index `i` gives
  `twoSidedStage c q J k kp N Dn i x`** (`|Σ_u(c(i, x))| ≤ N/Dn`), from the steps of the path
  through `i`, `canonical (c(i, x))`, `|μ(x)| ≤ U/V`, `pathApart Ru c 1 F₀ i x` and
  `Ru(x) ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)`.

Not proved here: every conjunct of `verticalStage`; the five hypotheses of
`two_sided_stage_of_vertical` just listed (on the vertical meshes they are derived in
`VerticalSchemaLift`, the identification `Ru(x) ≐ …` excepted); `1 ≤ V`, `1 ≤ F₀`, `1 ≤ Dn`.
-/

set_option autoImplicit false
set_option maxHeartbeats 6400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalHorner (evaluate qadd qmul canonical)
open GaussianRationalMetric (qsub qnegative bounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRootSchedule (binaryLength)
open GaussianUniformFiniteSumBound (summandsBounded)
open FinitePolePilotDisk (innerAgreement)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open WideTransformCharts (onDatum)
open AgreementChain (clockInputs)
open AnchorGermOverlap (anchorDegree stepConstant)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarCap)
open PoleSumStage (pathSteps)
open AgreementEndpointCentre (centrePoint)
open FarRightSums (untwistedRoots)
open VerticalWindowFamily (verticalWeight vertWindow verticalInputs)
open VerticalDominationRows (imaginaryTerms)
open VerticalBoundAbstract (twoSidedNum twoSidedDen)
open VerticalAgreementModel (vertModel vertModelStageBody vertModelInputs)
open VerticalAgreementCentre (two_sided_at_vertical_stage)
open VerticalCentreStep (mesh_bound_weaken)
open VerticalSegmentSchema (twoSidedStage)
open VerticalSchemaApart (pathApart path_apart_at path_apart_mono)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### What remains of `polarApart` -/

/-- The separation `e/F` of `z` from every twisted root, from the barrier point and from `r0`. -/
def restApart (rb r0 Rt z e F : PTm n) : Fm PTm n :=
  factorsApart Rt z e F ⋏ lower (qsub z rb) e F ⋏ lower (qsub z r0) e F

/-- **`polarApart` from the untwisted part and the rest.** -/
theorem polar_of_rest (rb r0 Ru Rt z e F : PTm n) (rest : Γ ⊢[PRAAx] restApart rb r0 Rt z e F)
    (un : Γ ⊢[PRAAx] factorsApart Ru z e F) : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt z e F :=
  .andI rest.andE₁ (.andI un rest.andE₂)

/-! ### The stage of the model without the untwisted separations -/

/-- `vertModelStageBody` with the two `polarApart` replaced by `restApart` and without the step
equation: (pole sum) the separations of the two centres from the twisted roots, the barrier and
`r0`, the two precision relations at `k+4+b`; (halves) the bounds of the weights at the stages
`t`, `t+1` and the payment at `k+5+b`; (anchor) the bounds and the compatibility of the two
scalars and the payment at `k+3+b`; (product) the truncation guard and the cap program. -/
def vertRestBody (rb r0 Ru Rt κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M J q Wp Wm Wd Λ Ag Ap Am Ah b t k x : PTm n) : Fm PTm n :=
  (restApart (inst1 rb x) (inst1 r0 x) (inst1 Rt x) (inst2 c t x) e F ⋏
    restApart (inst1 rb x) (inst1 r0 x) (inst1 Rt x) (inst2 c (succ t) x) e F ⋏
    le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (succ (k+two)+b))))
      (e*unit (succ (inst1 Kp x))) ⋏
    le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (succ (k+two)+b))))
      (e*pw J (succ (inst1 Kp x)))) ⋏
  (summandsBounded (verticalWeight wp ap Kp) (inst1 Nh x) (pairT t x) Wp Wd ⋏
    summandsBounded (verticalWeight wp ap Kp) (inst1 Nh x) (pairT (succ t) x) Wp Wd ⋏
    le (inst1 Nh x*Wp*unit (succ (succ (succ (k+two)+b)))) (Wd*unit q)) ⋏
  (summandsBounded (verticalWeight wm am Kp) (inst1 Nh x) (pairT t x) Wm Wd ⋏
    summandsBounded (verticalWeight wm am Kp) (inst1 Nh x) (pairT (succ t) x) Wm Wd ⋏
    le (inst1 Nh x*Wm*unit (succ (succ (succ (k+two)+b)))) (Wd*unit q)) ⋏
  (bounded (inst3 lam t (ap3 D t k x) x) Λ one ⋏
    bounded (inst3 lam (succ t) k x) Λ one ⋏
    (inst3 lam (succ t) k x ≐
      qmul (inst3 lam t (ap3 D t k x) x) (stepConstant (inst1 κ x) (inst1 Kp x))) ⋏
    le (Λ*unit (succ (succ (succ (k+two)+b)))) (unit q)) ⋏
  (le (monus (inst1 Kp x+inst1 Kp x) (inst1 Kp x)*((Ag+(Am+Ap))*Ah)*unit (succ (succ (k+two))))
      ((one*one)*unit (succ (inst1 Kp x))) ⋏
    le ((Ag+(Am+Ap))*Ah+one) (inst3 Aq t (ap3 D t k x) x))

/-- **One stage of the model from `vertRestBody`**, the separations of the two centres from the
untwisted roots and the step equation. -/
theorem model_body_of_rest (rb r0 Ru Rt μ κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M J q Wp Wm Wd Λ Ag Ap Am Ah b t k x : PTm n)
    (un : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (inst2 c t x) e F)
    (un' : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (inst2 c (succ t) x) e F)
    (hstep : Γ ⊢[PRAAx] qadd (inst2 c t x) (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐
      inst2 c (succ t) x)
    (rest : Γ ⊢[PRAAx] vertRestBody rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm Wd
      Λ Ag Ap Am Ah b t k x) :
    Γ ⊢[PRAAx] vertModelStageBody rb r0 Ru Rt μ κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm Wd
      Λ Ag Ap Am Ah b t k x := by
  unfold vertRestBody at rest
  unfold vertModelStageBody
  have pol := rest.andE₁
  exact .andI
    (.andI (polar_of_rest _ _ _ _ _ _ _ pol.andE₁ un)
      (.andI (polar_of_rest _ _ _ _ _ _ _ pol.andE₂.andE₁ un')
        (.andI hstep pol.andE₂.andE₂)))
    rest.andE₂

/-- `vertRestBody` at every stage `t < T` of the backward schedule. -/
def vertRestInputs (rb r0 Ru Rt κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M J q Wp Wm Wd Λ Ag Ap Am Ah b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    vertRestBody rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D (Syn.shift e) (Syn.shift F)
      (Syn.shift M) (Syn.shift J) (Syn.shift q) (Syn.shift Wp) (Syn.shift Wm) (Syn.shift Wd)
      (Syn.shift Λ) (Syn.shift Ag) (Syn.shift Ap) (Syn.shift Am) (Syn.shift Ah) (Syn.shift b) (var
        0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The stage inputs of the model from `vertRestInputs`, the steps of the path and the
separation of its centres from the untwisted roots.** -/
theorem vert_model_inputs_of_rest (rb r0 Ru Rt μ κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M J q Wp Wm Wd Λ Ag Ap Am Ah b T P x : PTm n)
    (steps : Γ ⊢[PRAAx] pathSteps μ c T x)
    (apart : Γ ⊢[PRAAx] pathApart Ru c e F T x)
    (rest : Γ ⊢[PRAAx] vertRestInputs rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm
      Wd Λ Ag Ap Am Ah b T P x) :
    Γ ⊢[PRAAx] vertModelInputs rb r0 Ru Rt μ κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm Wd Λ
      Ag Ap Am Ah b T P x := by
  unfold vertModelInputs
  ipra_enter [hlt] with [apart]
  exact model_body_of_rest rb r0 Ru Rt μ κ c wp ap wm am Nh Kp lam Aq D (Syn.shift e)
    (Syn.shift F) (Syn.shift M) (Syn.shift J) (Syn.shift q) (Syn.shift Wp) (Syn.shift Wm)
    (Syn.shift Wd) (Syn.shift Λ) (Syn.shift Ag) (Syn.shift Ap) (Syn.shift Am) (Syn.shift Ah)
    (Syn.shift b) (var 0) _ (Syn.shift x)
    (path_apart_at Ru c _ _ _ _ (var 0) apart (le_of_lt hlt))
    (path_apart_at Ru c _ _ _ _ (succ (var 0)) apart hlt)
    (steps.allOpen.wk.impE hlt) (rest.allOpen.wk.impE hlt)

/-! ### The hypotheses of the path that ends at the mesh point `i` -/

/-- What remains to be assumed for the path along the mesh `c` with the step vector `μ` that ends
at the mesh point `i` (the stage `T = i`), in the order of the hypotheses of
`two_sided_at_vertical_stage`:

(pole sum) `1 ≤ e`, `1 ≤ F`, `e·F₀ ≤ 1·F`, `polarBounds`, the three reaches
`(U/V)·2 ≤ e/(2F)`, `(U/V)·3/4 ≤ e/(2F)`, `(U/V)·(1/8) ≤ e/(Jg·F)`, `2 ≤ Jg`, `polarCap ≤ Ag`;
(degree, head, anchor) `1 ≤ R`, `1 ≤ Wd`, `Kp(x) ≐ anchorDegree R qd`, the bounds `R` of the
arguments of the two halves, the caps `Ap`, `Am` of the halves, `|κ(x)| ≤ R`, `1 ≤ Λ`,
`Λ·3^(2R) ≤ Ah`, `2·(Ag + Am + Ap + Ah) ≤ 2^b`;
(window) `1 ≤ Wdw`, the bounds `R` of the arguments of the window;
(stages `t < i`) `verticalInputs`, `vertRestInputs`, `clockInputs` at `T = i`, precision `P`;
(start) the agreement of the window with the model on the inner disk of the first chart at the
demand `horizon D i P 0 x`; `binaryLength (Kp(x)+1) ≤ P`;
(domination) `1 ≤ Bd`, `i ≤ 2^qd`, nonnegative real starting weights, purely imaginary arguments,
the stage-zero value of the window at most `Bn/Bd`;
(head at the centre) `1 ≤ Bpd`, `1 ≤ Bmd`, the bounds of the two halves at the centre;
(anchor value) `1 ≤ ll`, `1 ≤ ld`, `|lam(i, P, x)| ≥ ll/ld`;
(germ) `restApart` at the centre `c(i, x)`;
(dictionary) `q0`, `κr`, the two weight lists, the separations of `r0` and `chartOne r0` from the
two lists, `|c(i, x) − chartOne r0| ≥ e/F`;
(explicit part) `1 ≤ kl`, `1 ≤ kv`, `1 ≤ Bcd`, the bound of the regular part and the lower bound
of the factor at `c(i, x) − r0`;
(twisted) `1 ≤ Btd`, `|Σ_t(c(i, x))| ≤ Btn/Btd`;
(uniform bound) `twoSidedNum …·Dn ≤ N·twoSidedDen …`. -/
def verticalStage (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (e F M U V Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm n)
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm n)
    (F0 N Dn i x : PTm n) : Fm PTm n :=
  (le one e) ⋏ (
  (le one F) ⋏ (
  (le (e*F0) (one*F)) ⋏ (
  (polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x) (inst1 Wt x) M) ⋏ (
  (le (U*two*(two*F)) (e*(V*one))) ⋏ (
  (le (U*num 3*(two*F)) (e*(V*num 4))) ⋏ (
  (le two Jg) ⋏ (
  (le (U*(Jg*F)) (e*(V*num 8))) ⋏ (
  (le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag) ⋏ (
  (le one R) ⋏ (
  (le one Wd) ⋏ (
  (inst1 Kp x ≐ anchorDegree R qd) ⋏ (
  (summandsBounded ap (inst1 Nh x) x R one) ⋏ (
  (summandsBounded am (inst1 Nh x) x R one) ⋏ (
  (le (inst1 Nh x*(Wp*pw (num 3) (two*R))) (Ap*Wd)) ⋏ (
  (le (inst1 Nh x*(Wm*pw (num 3) (two*R))) (Am*Wd)) ⋏ (
  (bounded (inst1 κ x) R one) ⋏ (
  (le one Λ) ⋏ (
  (le (Λ*pw (num 3) (R*two)) Ah) ⋏ (
  (le (two*((Ag+(Am+Ap))+Ah)) (unit b)) ⋏ (
  (le one Wdw) ⋏ (
  (summandsBounded a (inst1 Nw x) x R one) ⋏ (
  (verticalInputs Wv a Nw Kp Aw D R qd Wnw Wdw i P x) ⋏ (
  (vertRestInputs rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M Jg qd Wp Wm Wd Λ Ag Ap Am Ah b
      i P x) ⋏ (
  (clockInputs (onDatum Kp) Aw Aq D i P x) ⋏ (
  (innerAgreement
      (inst3 (vertWindow Wv a Nw Kp) zero (horizon D i P zero x) x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ c wp ap wm am Nh Kp lam) zero
        (horizon D i P zero x) x)
      (horizon D i P zero x)) ⋏ (
  (le (binaryLength (succ (inst1 Kp x))) P) ⋏ (
  (le one Bd) ⋏ (
  (le i (pw two qd)) ⋏ (
  (positiveTerms Wv (inst1 Nw x) x) ⋏ (
  (imaginaryTerms a (inst1 Nw x) x) ⋏ (
  (bounded (evaluate (inst3 (vertWindow Wv a Nw Kp) zero q0v x) centrePoint) Bn Bd) ⋏ (
  (le one Bpd) ⋏ (
  (le one Bmd) ⋏ (
  (bounded (evaluate (inst3 (vertWindow wp ap Nh Kp) i P x) centrePoint) Bpn Bpd) ⋏ (
  (bounded (evaluate (inst3 (vertWindow wm am Nh Kp) i P x) centrePoint) Bmn Bmd) ⋏ (
  (le one ll) ⋏ (
  (le one ld) ⋏ (
  (lower (inst3 lam i P x) ll ld) ⋏ (
  (restApart (inst1 rb x) (inst1 r0 x) (inst1 Rt x) (inst2 c i x) e F) ⋏ (
  (inst1 q0 x ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst1 r0 x))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst1 r0 x))) ⋏ (
  (κr ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x)))) ⋏ (
  (weightsFrom (inst1 Wu x) (inst1 Ru x) (reciprocal f) (inst1 r0 x) (length (inst1 Ru x))) ⋏ (
  (weightsFrom (inst1 Wt x) (inst1 Rt x) (qnegative (reciprocal f)) (inst1 r0 x)
      (length (inst1 Rt x))) ⋏ (
  (factorsApart (inst1 Ru x) (inst1 r0 x) e F) ⋏ (
  (factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F) ⋏ (
  (factorsApart (inst1 Rt x) (inst1 r0 x) e F) ⋏ (
  (factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F) ⋏ (
  (lower (qsub (inst2 c i x) (chartOne (inst1 r0 x))) e F) ⋏ (
  (le one kl) ⋏ (
  (le one kv) ⋏ (
  (le one Bcd) ⋏ (
  (bounded
      (ReferenceModelAlgebra.regular (inst1 K x) (qsub (inst1 rb x) (inst1 r0 x)) κr f
        (qsub (inst2 c i x) (inst1 r0 x))) Bcn Bcd) ⋏ (
  (lower (ReferenceModelAlgebra.factor f (qsub (inst2 c i x) (inst1 r0 x))) kl kv) ⋏ (
  (le one Btd) ⋏ (
  (bounded (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 c i x)) Btn Btd) ⋏
  (le
    (twoSidedNum (Bn*num 3) Bd one (unit (monus P (binaryLength (succ (inst1 Kp x))))) ll ld
        Bpn Bpd Bmn Bmd (polarRadius (inst1 Ru x) (inst1 Rt x) F M)
        (e*pw Jg (succ (inst1 Kp x))) kl kv Bcn Bcd Btn Btd*Dn)
    (N*twoSidedDen Bd (unit (monus P (binaryLength (succ (inst1 Kp x))))) ll Bpd Bmd
        (e*pw Jg (succ (inst1 Kp x))) kl Bcd
          Btd)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- **One mesh point: the hypotheses of the path that ends at the mesh point `i` give the bound
`N/Dn` of the modulus of the untwisted root sum there.** `apart` is the separation of the centres
`j ≤ i` from the untwisted list at the distance `1/F₀` (from the margins), `steps` the steps of
the path, `eRu` the identification of the untwisted list of the model. -/
theorem two_sided_stage_of_vertical (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (e F M U V Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P : PTm n)
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm n)
    (F0 qm Jm km kpm N Dn i x : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (steps : Γ ⊢[PRAAx] pathSteps μ c i x) (hc : Γ ⊢[PRAAx] canonical (inst2 c i x))
    (hF0 : Γ ⊢[PRAAx] le one F0) (apart : Γ ⊢[PRAAx] pathApart Ru c one F0 i x)
    (hDn : Γ ⊢[PRAAx] le one Dn)
    (eRu : Γ ⊢[PRAAx] inst1 Ru x ≐
      append (untwistedRoots qm Jm km) (PrincipalTaylorSplit.roots qm Jm kpm))
    (st : Γ ⊢[PRAAx] verticalStage Wv a Nw K rb q0 r0 Ru Wu Rt Wt μ κ c wp ap wm am Nh Kp lam Aw
      Aq D e F M U V Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b P q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd F0 N Dn i x) :
    Γ ⊢[PRAAx] twoSidedStage c qm Jm km kpm N Dn i x := by
  unfold verticalStage at st
  ipra_rcases st as ⟨he, hF, sep, bnd, reach, reach34, hJ, reachJ, hAg, hR, hWd, hK, rest1⟩
  ipra_rcases rest1 as ⟨rowsAp, rowsAm, hAp, hAm, hκ, hΛ, hAh, hb, hWdw, rowsA, window, rest2⟩
  ipra_rcases rest2 as ⟨restIn, clocks, start, hP, hBd, hT, posW, imagA, h0, hBp, hBm, rest3⟩
  ipra_rcases rest3 as ⟨headPos, headNeg, hll, hld, lamLower, farRest, hq0, hκr, hWu, hWt, rest4⟩
  ipra_rcases rest4 as ⟨farU0, farU1, farT0, farT1, far1, hkl, hkv, hBc, explicitPart,
    weightLower, rest5⟩
  ipra_rcases rest5 as ⟨hBt, twisted, hN⟩
  have apart' := path_apart_mono Ru c one F0 e F i x hF0 hF sep apart
  have model := vert_model_inputs_of_rest rb r0 Ru Rt μ κ c wp ap wm am Nh Kp lam Aq D e F M Jg qd
    Wp Wm Wd Λ Ag Ap Am Ah b i P x steps apart' restIn
  have far := polar_of_rest _ _ _ _ _ _ _ farRest
    (path_apart_at Ru c e F i x i apart' (le_refl i))
  have hE1 := unit_positive (Γ := Γ) (monus P (binaryLength (succ (inst1 Kp x))))
  have hden : Γ ⊢[PRAAx] le one
      (twoSidedDen Bd (unit (monus P (binaryLength (succ (inst1 Kp x))))) ll Bpd Bmd
        (e*pw Jg (succ (inst1 Kp x))) kl Bcd Btd) := by ipra_pos
  unfold twoSidedStage
  exact mesh_bound_weaken c qm Jm km kpm (inst1 Ru x) (inst2 c i x) _ _ N Dn i x hden hDn hN eRu
    (.eqRefl _)
    (two_sided_at_vertical_stage Wv a Nw K rb q0 r0 Ru Wu Rt Wt μ κ c wp ap wm am Nh Kp lam Aw Aq
      D e F M U V Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b i P x q0v Bn Bd κr f ll ld Bpn Bpd Bmn
      Bmd kl kv Bcn Bcd Btn Btd he hF hV bnd hμ reach reach34 hJ reachJ hAg hR hWd hK rowsAp
      rowsAm hAp hAm hκ hΛ hAh hb hWdw rowsA window model clocks start hP hBd hT posW imagA h0
      hBp hBm headPos headNeg hll hld lamLower hc far hq0 hκr hWu hWt farU0 farU1 farT0 farT1
      far1 hkl hkv hBc explicitPart weightLower hBt twisted)

#print axioms polar_of_rest
#print axioms model_body_of_rest
#print axioms vert_model_inputs_of_rest
#print axioms two_sided_stage_of_vertical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaStage
