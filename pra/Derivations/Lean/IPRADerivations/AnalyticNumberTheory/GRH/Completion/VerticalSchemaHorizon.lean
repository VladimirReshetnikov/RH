import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaStage

/-!
# The stage hypotheses of the long chain give those of every shorter chain

`VerticalSchemaLift.verticalSchema` is doubly indexed: at the mesh index `i` it asks the three
schemas `verticalInputs`, `vertRestInputs`, `clockInputs` over the stages `t < i` at the demands
`horizon D i P_i (t+1) x`, and the starting agreement at the demand `horizon D i P_i 0 x`, where
`P_i` is the precision of the chain of `i` stages. The demands depend on `i` through the number of
stages AND through `P_i`.

`Foundations.BackwardDemand.horizon D T P t x` is the backward recursion
`horizon D T P T x ≐ P`, `horizon D T P t x ≐ D(t, horizon D T P (t+1) x, x)` for `t < T`. Hence
the chain of `i ≤ T` stages that ends with the precision `P_i = horizon D T P i x` (the demand of
the long chain at its stage `i`) has, at every stage `t ≤ i`, exactly the demand of the long chain:

    `horizon D i (horizon D T P i x) t x ≐ horizon D T P t x`        (`horizon_restart`).

So for this choice of the precisions no monotonicity in the precision is needed: the hypotheses of
the short chain are the hypotheses of the long chain at the same stages, and the starting
agreement is ONE formula for all `i`.

## Results (arbitrary terms, arbitrary context)

* `backward_restart`, `horizon_restart`: the identity above, for `t ≤ i ≤ T`;
* `vertical_body_congr`, `rest_body_congr`, `clock_body_congr`: the three stage bodies respect a
  derived equation of the demand (substitution lemmas `subst_verticalStageBody`,
  `subst_vertRestBody`, `subst_clockBody`, `subst_restApart` are generated here);
* `vertical_inputs_restrict`, `vert_rest_inputs_restrict`, `clock_inputs_restrict`: **each of the
  three schemas at `(T, P)` gives the schema at `(i, horizon D T P i x)` for every `i ≤ T`** (the
  scalar constants unchanged);
* `start_restrict`: **the starting agreement at the demand `horizon D T P 0 x` is the starting
  agreement of the chain of `i` stages with the precision `horizon D T P i x`**;
* `vertical_stage_of_top`: **`VerticalSchemaStage.verticalStage` at the index `i ≤ T` with the
  precision `horizon D T P i x` from ONE set `window`, `rest`, `clocks`, `start` of stage
  hypotheses of the chain of `T` stages**, the scalars independent of `i`, and the remaining
  conjuncts of `verticalStage` (one index, no binder).

Not proved here: nothing is said about the conjuncts of `verticalStage` that are stated AT the
centre `c(i, x)` or at the precision `P_i` (the bounds of the two halves of the head at the
centre, the lower bound of the anchor scalar, `restApart` and the dictionary at the centre, the
explicit part, the twisted root sum, `binaryLength (Kp(x)+1) ≤ P_i`, the comparison with the
uniform bound): they do not follow from their instances at the top index and stay hypotheses of
`vertical_stage_of_top`. The schema `VerticalSchemaLift.verticalSchema` itself is not derived
from hypotheses of the outer context: carrying `window`, `rest`, `clocks`, `start` and the
conjuncts that do not depend on `i` under the binder of the mesh index needs substitution lemmas
for `verticalInputs`, `vertRestInputs`, `clockInputs`, `imaginaryTerms`, `weightsFrom`, `logMean`
and the other formulas of the stage, which are not stated.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaHorizon

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (backward horizon backward_zero backward_succ
  backward_index_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalHorner (evaluate)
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
open WideTransformPair (subst_stepDemand)
open AgreementChainModel (clockBody)
open AgreementChain (clockInputs)
open AnchorGermOverlap (anchorDegree)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarBounds polarRadius polarCap)
open AgreementEndpointCentre (centrePoint)
open VerticalWindowFamily (verticalStageBody vertWindow verticalInputs)
open VerticalDominationRows (imaginaryTerms)
open VerticalBoundAbstract (twoSidedNum twoSidedDen)
open VerticalAgreementModel (vertModel)
open VerticalSchemaStage (restApart vertRestBody vertRestInputs verticalStage)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The backward schedule restarted at a stage -/

/-- One step of the restart: the backward recursion of the short chain follows that of the long
chain. `K` is the terminal demand of the short chain. -/
theorem backward_restart_step (D : PR 3) (T P K i v x : PTm n) (hi : Γ ⊢[PRAAx] le i T)
    (hs : Γ ⊢[PRAAx] lt v i)
    (ih : Γ ⊢[PRAAx] backward D i K v x ≐ backward D T P (monus T i + v) x) :
    Γ ⊢[PRAAx] backward D i K (succ v) x ≐ backward D T P (monus T i + succ v) x := by
  have ar : Γ ⊢[PRAAx] monus T (succ (monus T i + v)) ≐ monus i (succ v) :=
    Common.monus_of_eq
      ((eq_add_of_le hi).eqTrans ((congrAdd (eq_add_of_le hs) (.eqRefl _)).eqTrans (by ipra_ring)))
  exact (backward_succ D i K v x).eqTrans
    ((congrAp3 D ar.eqSymm ih (.eqRefl _)).eqTrans
      ((backward_index_congr D T P x (add_succ (monus T i) v)).eqTrans
        (backward_succ D T P _ x)).eqSymm)

/-- The chain of `i ≤ T` stages that ends with the demand of the long chain at its stage `i` has
the demands of the long chain, in the backward indexing. -/
theorem backward_restart (D : PR 3) (T P i j x : PTm n) (hi : Γ ⊢[PRAAx] le i T)
    (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] backward D i (horizon D T P i x) j x ≐ backward D T P (monus T i + j) x := by
  ipra_qfind_upto j with
    (backward D (Syn.shift i)
        (horizon D (Syn.shift T) (Syn.shift P) (Syn.shift i) (Syn.shift x)) (var 0) (Syn.shift x) ≐
      backward D (Syn.shift T) (Syn.shift P) (monus (Syn.shift T) (Syn.shift i) + var 0)
        (Syn.shift x))
  · exact (backward_zero D i _ x).eqTrans (backward_index_congr D T P x (add_zero _).eqSymm)
  · ipra_step [ih, hlt] with [hi, hj]
    exact backward_restart_step D _ _ _ _ (var 0) _ hi (lt_of_lt_of_le hlt hj) ih

/-- **The demands of the chain of `i ≤ T` stages with the precision `horizon D T P i x` are the
demands of the chain of `T` stages with the precision `P`**, at every stage `t ≤ i`. -/
theorem horizon_restart (D : PR 3) (T P i t x : PTm n) (hi : Γ ⊢[PRAAx] le i T)
    (ht : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] horizon D i (horizon D T P i x) t x ≐ horizon D T P t x :=
  (backward_restart D T P i (monus i t) x hi (Common.monus_le_self i t)).eqTrans
    (backward_index_congr D T P x
      (Common.monus_of_eq (a := T) (b := t) (d := monus T i + monus i t)
        ((eq_add_of_le hi).eqTrans
          ((congrAdd (eq_add_of_le ht) (.eqRefl _)).eqTrans (by ipra_ring)))).eqSymm)

/-! ### The stage bodies respect an equation of the demand -/

ipra_subst verticalStageBody
ipra_subst clockBody
ipra_subst restApart
ipra_subst vertRestBody

theorem vertical_body_inst (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Wn Wd t k x : PTm n) :
    (verticalStageBody W a Nw Kp Aw D (Syn.shift R) (Syn.shift q) (Syn.shift Wn) (Syn.shift Wd)
      (Syn.shift t) (var 0) (Syn.shift x)).subst (Syn.inst k) =
      verticalStageBody W a Nw Kp Aw D R q Wn Wd t k x := by
  simp [Syn.inst_zero, Syn.subst_inst_shift]

/-- The stage body of the window respects a derived equation of the demand. -/
theorem vertical_body_congr (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Wn Wd t x : PTm n) {k k' : PTm n} (h : Γ ⊢[PRAAx] k ≐ k')
    (body : Γ ⊢[PRAAx] verticalStageBody W a Nw Kp Aw D R q Wn Wd t k x) :
    Γ ⊢[PRAAx] verticalStageBody W a Nw Kp Aw D R q Wn Wd t k' x :=
  eqSubst1_of_eq _ (vertical_body_inst W a Nw Kp Aw D R q Wn Wd t k x)
    (vertical_body_inst W a Nw Kp Aw D R q Wn Wd t k' x) h body

theorem clock_body_inst (Dg Aw Aq : PTm 3) (D : PR 3) (t k x : PTm n) :
    (clockBody Dg Aw Aq D (Syn.shift t) (var 0) (Syn.shift x)).subst (Syn.inst k) =
      clockBody Dg Aw Aq D t k x := by
  simp [Syn.inst_zero, Syn.subst_inst_shift]

/-- The clock of a stage respects a derived equation of the demand. -/
theorem clock_body_congr (Dg Aw Aq : PTm 3) (D : PR 3) (t x : PTm n) {k k' : PTm n}
    (h : Γ ⊢[PRAAx] k ≐ k') (body : Γ ⊢[PRAAx] clockBody Dg Aw Aq D t k x) :
    Γ ⊢[PRAAx] clockBody Dg Aw Aq D t k' x :=
  eqSubst1_of_eq _ (clock_body_inst Dg Aw Aq D t k x) (clock_body_inst Dg Aw Aq D t k' x) h body

theorem rest_body_inst (rb r0 Ru Rt κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M J q Wp Wm Wd Λ Ag Ap Am Ah b t k x : PTm n) :
    (vertRestBody rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D (Syn.shift e) (Syn.shift F)
      (Syn.shift M) (Syn.shift J) (Syn.shift q) (Syn.shift Wp) (Syn.shift Wm) (Syn.shift Wd)
      (Syn.shift Λ) (Syn.shift Ag) (Syn.shift Ap) (Syn.shift Am) (Syn.shift Ah) (Syn.shift b)
      (Syn.shift t) (var 0) (Syn.shift x)).subst (Syn.inst k) =
      vertRestBody rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm Wd Λ Ag Ap Am Ah b
        t k x := by
  simp [Syn.inst_zero, Syn.subst_inst_shift]

/-- The stage body of the model (without the untwisted separations) respects a derived equation
of the demand. -/
theorem rest_body_congr (rb r0 Ru Rt κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M J q Wp Wm Wd Λ Ag Ap Am Ah b t x : PTm n) {k k' : PTm n} (h : Γ ⊢[PRAAx] k ≐ k')
    (body : Γ ⊢[PRAAx] vertRestBody rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm Wd
      Λ Ag Ap Am Ah b t k x) :
    Γ ⊢[PRAAx] vertRestBody rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm Wd Λ Ag Ap
      Am Ah b t k' x :=
  eqSubst1_of_eq _
    (rest_body_inst rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm Wd Λ Ag Ap Am Ah b
      t k x)
    (rest_body_inst rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm Wd Λ Ag Ap Am Ah b
      t k' x) h body

/-! ### The schemas of the long chain restricted to a shorter one -/

/-- **The stage inputs of the window for the chain of `T` stages give those of the chain of
`i ≤ T` stages with the precision `horizon D T P i x`.** -/
theorem vertical_inputs_restrict (W a : PTm 2) (Nw Kp : PTm 1) (Aw : PTm 3) (D : PR 3)
    (R q Wn Wd T P i x : PTm n) (hi : Γ ⊢[PRAAx] le i T)
    (inputs : Γ ⊢[PRAAx] verticalInputs W a Nw Kp Aw D R q Wn Wd T P x) :
    Γ ⊢[PRAAx] verticalInputs W a Nw Kp Aw D R q Wn Wd i (horizon D T P i x) x := by
  unfold verticalInputs
  ipra_enter [hlt] with [hi]
  exact vertical_body_congr W a Nw Kp Aw D (Syn.shift R) (Syn.shift q) (Syn.shift Wn)
    (Syn.shift Wd) (var 0) (Syn.shift x)
    (horizon_restart D (Syn.shift T) (Syn.shift P) (Syn.shift i) (succ (var 0)) (Syn.shift x) hi
      hlt).eqSymm
    (inputs.allOpen.wk.impE (lt_of_lt_of_le hlt hi))

/-- **The clocks of the chain of `T` stages give those of the chain of `i ≤ T` stages with the
precision `horizon D T P i x`.** -/
theorem clock_inputs_restrict (Dg Aw Aq : PTm 3) (D : PR 3) (T P i x : PTm n)
    (hi : Γ ⊢[PRAAx] le i T) (inputs : Γ ⊢[PRAAx] clockInputs Dg Aw Aq D T P x) :
    Γ ⊢[PRAAx] clockInputs Dg Aw Aq D i (horizon D T P i x) x := by
  unfold clockInputs
  ipra_enter [hlt] with [hi]
  exact clock_body_congr Dg Aw Aq D (var 0) (Syn.shift x)
    (horizon_restart D (Syn.shift T) (Syn.shift P) (Syn.shift i) (succ (var 0)) (Syn.shift x) hi
      hlt).eqSymm
    (inputs.allOpen.wk.impE (lt_of_lt_of_le hlt hi))

/-- **The stage inputs of the model (without the untwisted separations) for the chain of `T`
stages give those of the chain of `i ≤ T` stages with the precision `horizon D T P i x`.** -/
theorem vert_rest_inputs_restrict (rb r0 Ru Rt κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2)
    (Nh Kp : PTm 1) (lam Aq : PTm 3) (D : PR 3)
    (e F M J q Wp Wm Wd Λ Ag Ap Am Ah b T P i x : PTm n) (hi : Γ ⊢[PRAAx] le i T)
    (inputs : Γ ⊢[PRAAx] vertRestInputs rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp
      Wm Wd Λ Ag Ap Am Ah b T P x) :
    Γ ⊢[PRAAx] vertRestInputs rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M J q Wp Wm Wd Λ Ag
      Ap Am Ah b i (horizon D T P i x) x := by
  unfold vertRestInputs
  ipra_enter [hlt] with [hi]
  exact rest_body_congr rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D (Syn.shift e) (Syn.shift F)
    (Syn.shift M) (Syn.shift J) (Syn.shift q) (Syn.shift Wp) (Syn.shift Wm) (Syn.shift Wd)
    (Syn.shift Λ) (Syn.shift Ag) (Syn.shift Ap) (Syn.shift Am) (Syn.shift Ah) (Syn.shift b) (var 0)
    (Syn.shift x)
    (horizon_restart D (Syn.shift T) (Syn.shift P) (Syn.shift i) (succ (var 0)) (Syn.shift x) hi
      hlt).eqSymm
    (inputs.allOpen.wk.impE (lt_of_lt_of_le hlt hi))

/-! ### The starting agreement -/

theorem start_inst (W Q : PTm 3) (k x : PTm n) :
    (innerAgreement (inst3 W zero (var 0) (Syn.shift x)) (inst3 Q zero (var 0) (Syn.shift x))
      (var 0)).subst (Syn.inst k) =
      innerAgreement (inst3 W zero k x) (inst3 Q zero k x) k := by
  simp [Syn.inst_zero, Syn.subst_inst_shift]

/-- **The starting agreement of the chain of `T` stages is the starting agreement of the chain of
`i ≤ T` stages with the precision `horizon D T P i x`.** -/
theorem start_restrict (W Q : PTm 3) (D : PR 3) (T P i x : PTm n) (hi : Γ ⊢[PRAAx] le i T)
    (start : Γ ⊢[PRAAx] innerAgreement (inst3 W zero (horizon D T P zero x) x)
      (inst3 Q zero (horizon D T P zero x) x) (horizon D T P zero x)) :
    Γ ⊢[PRAAx] innerAgreement
      (inst3 W zero (horizon D i (horizon D T P i x) zero x) x)
      (inst3 Q zero (horizon D i (horizon D T P i x) zero x) x)
      (horizon D i (horizon D T P i x) zero x) :=
  eqSubst1_of_eq _ (start_inst W Q (horizon D T P zero x) x)
    (start_inst W Q (horizon D i (horizon D T P i x) zero x) x)
    (horizon_restart D T P i zero x hi (zero_le i)).eqSymm start

/-! ### One set of stage hypotheses at the top index -/

/-- **`verticalStage` at the index `i ≤ T` from ONE set of stage hypotheses of the chain of `T`
stages.** The scalars do not depend on `i`; the precision at the index `i` is
`horizon D T P i x`. The three schemas over the stages and the starting agreement are those of
the chain of `T` stages with the precision `P` (`window`, `rest`, `clocks`, `start`); the other
hypotheses are the conjuncts of `verticalStage`, those stated at the centre `c(i, x)` or at the
precision of the index `i` included (`hP`, `hT`, `headPos`, `headNeg`, `lamLower`, `farRest`,
`far1`, `explicitPart`, `weightLower`, `twisted`, `hN`). -/
theorem vertical_stage_of_top (Wv a : PTm 2) (Nw : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (c : PTm 2) (wp ap wm am : PTm 2) (Nh Kp : PTm 1)
    (lam Aw Aq : PTm 3) (D : PR 3)
    (e F M U V Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b T P : PTm n)
    (q0v Bn Bd κr f ll ld Bpn Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd : PTm n)
    (F0 N Dn i x : PTm n) (hi : Γ ⊢[PRAAx] le i T)
    (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F)
    (sep : Γ ⊢[PRAAx] le (e*F0) (one*F))
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (reach : Γ ⊢[PRAAx] le (U*two*(two*F)) (e*(V*one)))
    (reach34 : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hJ : Γ ⊢[PRAAx] le two Jg)
    (reachJ : Γ ⊢[PRAAx] le (U*(Jg*F)) (e*(V*num 8)))
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag)
    (hR : Γ ⊢[PRAAx] le one R)
    (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R qd)
    (rowsAp : Γ ⊢[PRAAx] summandsBounded ap (inst1 Nh x) x R one)
    (rowsAm : Γ ⊢[PRAAx] summandsBounded am (inst1 Nh x) x R one)
    (hAp : Γ ⊢[PRAAx] le (inst1 Nh x*(Wp*pw (num 3) (two*R))) (Ap*Wd))
    (hAm : Γ ⊢[PRAAx] le (inst1 Nh x*(Wm*pw (num 3) (two*R))) (Am*Wd))
    (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) R one)
    (hΛ : Γ ⊢[PRAAx] le one Λ)
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) (R*two)) Ah)
    (hb : Γ ⊢[PRAAx] le (two*((Ag+(Am+Ap))+Ah)) (unit b))
    (hWdw : Γ ⊢[PRAAx] le one Wdw)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a (inst1 Nw x) x R one)
    (window : Γ ⊢[PRAAx] verticalInputs Wv a Nw Kp Aw D R qd Wnw Wdw T P x)
    (rest : Γ ⊢[PRAAx] vertRestInputs rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M Jg qd Wp Wm
      Wd Λ Ag Ap Am Ah b T P x)
    (clocks : Γ ⊢[PRAAx] clockInputs (onDatum Kp) Aw Aq D T P x)
    (start : Γ ⊢[PRAAx] innerAgreement
      (inst3 (vertWindow Wv a Nw Kp) zero (horizon D T P zero x) x)
      (inst3 (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ c wp ap wm am Nh Kp lam) zero
        (horizon D T P zero x) x)
      (horizon D T P zero x))
    (hP : Γ ⊢[PRAAx] le (binaryLength (succ (inst1 Kp x))) (horizon D T P i x))
    (hBd : Γ ⊢[PRAAx] le one Bd)
    (hT : Γ ⊢[PRAAx] le i (pw two qd))
    (posW : Γ ⊢[PRAAx] positiveTerms Wv (inst1 Nw x) x)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a (inst1 Nw x) x)
    (h0 : Γ ⊢[PRAAx] bounded (evaluate (inst3 (vertWindow Wv a Nw Kp) zero q0v x) centrePoint)
      Bn Bd)
    (hBp : Γ ⊢[PRAAx] le one Bpd)
    (hBm : Γ ⊢[PRAAx] le one Bmd)
    (headPos : Γ ⊢[PRAAx] bounded
      (evaluate (inst3 (vertWindow wp ap Nh Kp) i (horizon D T P i x) x) centrePoint) Bpn Bpd)
    (headNeg : Γ ⊢[PRAAx] bounded
      (evaluate (inst3 (vertWindow wm am Nh Kp) i (horizon D T P i x) x) centrePoint) Bmn Bmd)
    (hll : Γ ⊢[PRAAx] le one ll)
    (hld : Γ ⊢[PRAAx] le one ld)
    (lamLower : Γ ⊢[PRAAx] lower (inst3 lam i (horizon D T P i x) x) ll ld)
    (farRest : Γ ⊢[PRAAx] restApart (inst1 rb x) (inst1 r0 x) (inst1 Rt x) (inst2 c i x) e F)
    (hq0 : Γ ⊢[PRAAx] inst1 q0 x ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst1 r0 x))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst1 r0 x)))
    (hκr : Γ ⊢[PRAAx] κr ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x))))
    (hWu : Γ ⊢[PRAAx] weightsFrom (inst1 Wu x) (inst1 Ru x) (reciprocal f) (inst1 r0 x)
      (length (inst1 Ru x)))
    (hWt : Γ ⊢[PRAAx] weightsFrom (inst1 Wt x) (inst1 Rt x) (qnegative (reciprocal f)) (inst1 r0 x)
      (length (inst1 Rt x)))
    (farU0 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (inst1 r0 x) e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (inst1 r0 x) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub (inst2 c i x) (chartOne (inst1 r0 x))) e F)
    (hkl : Γ ⊢[PRAAx] le one kl)
    (hkv : Γ ⊢[PRAAx] le one kv)
    (hBc : Γ ⊢[PRAAx] le one Bcd)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular (inst1 K x) (qsub (inst1 rb x) (inst1 r0 x)) κr f
        (qsub (inst2 c i x) (inst1 r0 x))) Bcn Bcd)
    (weightLower : Γ ⊢[PRAAx] lower
      (ReferenceModelAlgebra.factor f (qsub (inst2 c i x) (inst1 r0 x))) kl kv)
    (hBt : Γ ⊢[PRAAx] le one Btd)
    (twisted : Γ ⊢[PRAAx] bounded (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst2 c i x))
      Btn Btd)
    (hN : Γ ⊢[PRAAx] le
      (twoSidedNum (Bn*num 3) Bd one
        (unit (monus (horizon D T P i x) (binaryLength (succ (inst1 Kp x))))) ll ld
        Bpn Bpd Bmn Bmd (polarRadius (inst1 Ru x) (inst1 Rt x) F M)
        (e*pw Jg (succ (inst1 Kp x))) kl kv Bcn Bcd Btn Btd*Dn)
      (N*twoSidedDen Bd
        (unit (monus (horizon D T P i x) (binaryLength (succ (inst1 Kp x))))) ll Bpd Bmd
        (e*pw Jg (succ (inst1 Kp x))) kl Bcd
          Btd)) :
    Γ ⊢[PRAAx] verticalStage Wv a Nw K rb q0 r0 Ru Wu Rt Wt μ κ c wp ap wm am Nh Kp lam Aw Aq D e F
      M U V Jg R qd Wnw Wdw Wp Wm Wd Λ Ag Ap Am Ah b (horizon D T P i x) q0v Bn Bd κr f ll ld Bpn
      Bpd Bmn Bmd kl kv Bcn Bcd Btn Btd F0 N Dn i x := by
  unfold verticalStage
  exact .andI he (.andI hF (.andI sep (.andI bnd (.andI reach (.andI reach34 (.andI hJ (.andI reachJ
    (.andI hAg (.andI hR (.andI hWd (.andI hK (.andI rowsAp (.andI rowsAm (.andI hAp (.andI hAm
    (.andI hκ (.andI hΛ (.andI hAh (.andI hb (.andI hWdw (.andI rowsA
    (.andI (vertical_inputs_restrict Wv a Nw Kp Aw D R qd Wnw Wdw T P i x hi window)
      (.andI
        (vert_rest_inputs_restrict rb r0 Ru Rt κ c wp ap wm am Nh Kp lam Aq D e F M Jg qd Wp Wm Wd Λ
          Ag Ap Am Ah b T P i x hi rest)
    (.andI (clock_inputs_restrict (onDatum Kp) Aw Aq D T P i x hi clocks)
      (.andI
        (start_restrict (vertWindow Wv a Nw Kp)
          (vertModel K rb q0 r0 Ru Wu Rt Wt μ κ c wp ap wm am Nh Kp lam) D T P i x hi start)
    (.andI hP (.andI hBd (.andI hT (.andI posW (.andI imagA (.andI h0 (.andI hBp (.andI hBm
    (.andI headPos (.andI headNeg (.andI hll (.andI hld (.andI lamLower (.andI farRest (.andI hq0
    (.andI hκr (.andI hWu (.andI hWt (.andI farU0 (.andI farU1 (.andI farT0 (.andI farT1 (.andI far1
    (.andI hkl (.andI hkv (.andI hBc (.andI explicitPart (.andI weightLower (.andI hBt
    (.andI twisted hN)))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms backward_restart_step
#print axioms backward_restart
#print axioms horizon_restart
#print axioms vertical_body_congr
#print axioms clock_body_congr
#print axioms rest_body_congr
#print axioms vertical_inputs_restrict
#print axioms clock_inputs_restrict
#print axioms vert_rest_inputs_restrict
#print axioms start_restrict
#print axioms vertical_stage_of_top

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalSchemaHorizon
