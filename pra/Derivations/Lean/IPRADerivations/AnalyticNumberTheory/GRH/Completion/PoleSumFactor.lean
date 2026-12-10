import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinFactor

/-!
# The node-source continuation with the germs of the weighted pole sum times a factor family

`ModelJoinTop` (section 2): the continuation asks for germs of `2^(−ν)·2^(rs)·Ψ(s)` in the chart of
each stage. `PoleSumAlgebra.regular_eq_reference`: with `κ = G(1)` the reference model `Ψ` is the
weighted pole sum `PoleSumAlgebra.polarModel`, with poles at the roots, at `β` and at `s = 0`, and
no pole at `s = 1`. `PoleSumStage.polarProgram` is the family of its germs along a path of centres.
Here the germ program is

  `productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H`

(`ModelJoinProduct`): the chart of the pole sum times a factor germ `H(t,p,x)` of the same degree,
truncated to that degree. `H` is a free program of `(stage, demand, datum)`, meant to be the germ of
the anchor factor `2^(−ν)·2^(rs)` (entire, zero free): see `PoleSumAnchor`. Unlike
`ModelJoinFactor.factor_join_contradiction`, the factor has no pole, so nothing forbids a centre
near `s = 1`. Notation of `PoleSumChart`: `A = (N_t + N_u + 2)·M·2F` (`polarRadius`),
`C = (N_t + N_u + 2)·M·3F` (`polarCap`), separation `δ = e/F`.

* `polarSide`: the inputs of the pole sum at one stage, with the degrees `d` of `(t, D(t,k,x))` and
  `d' = ⌊k/5⌋ ∸ 1` of `(t+1, k)`: the separations (`polarApart`) of `ctr(t,x)`, `ctr(t+1,x)`,
  `C ≤ Ag`, `A·2^(k+4+b) ≤ e·2^(d+1)` and `A·2^(k+4+b) ≤ e·J^(d'+1)`;
* `factorSide`: the inputs of the factor: the lengths of `H(t,p,x)`, `H(t+1,k,x)`, their caps `Ah`
  on `|ζ| ≤ 64`, their overlap with error `2^(−(k+3+b))`;
* `productSide`: `2(Ag + Ah) ≤ 2^b`, the guards `d·Ag·Ah·2^(k+4) ≤ 2^(d+1)` and
  `d'·Ag·Ah·2^(k+4) ≤ 64^(d'+1)`, and `Ag·Ah + 1 ≤ cap(t,x)`;
* `polar_factor_stage`: the three sides, the step and the global hypotheses (`1 ≤ e, F, V`,
  `polarBounds`, `|μ| ≤ U/V`, `(U/V)·64 ≤ e/(2F)`, `2 ≤ J`, `(U/V)·(1/8) ≤ e/(J·F)`) give
  `ModelJoinProduct.productStageBody`; the change of centre of the charts is
  `PoleSumChart.polar_overlap`;
* `polarFactorPathInputs`, `product_path_of_polar`: the same at the stages `0 < t < T`;
* `polar_factor_final_germ`: the germ of the last stage;
* `pole_sum_join_contradiction`: **every formula follows from the hypotheses of
  `OffAxisTop.node_join_contradiction_germ` for this germ program, with `germsPos`, `hC₁`, `hC`,
  `hcan`, `germ` replaced by the inputs of the pole sum and of the factor.**

Not proved here (the complete list of hypotheses of `pole_sum_join_contradiction`):
(i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar`, unchanged;
(ii, pole sum and factor) `he`, `hF`, `hV`; `bnd` (`polarBounds`: `|Wt_i|, |Wu_i|, |K|, |q0| ≤ Mw`);
`hμ`, `reach` (`(U/V)·64 ≤ e/(2F)`), `hJ`, `reachJ`; `steps` (`PoleSumStage.pathSteps`, discharged by
`PoleSumStage.join_steps` on the stage path of the continuation); `path` (`polarFactorPathInputs`:
`polarSide`, `factorSide`, `productSide` at every stage `0 < t < T`); at the last stage `farT`
(`polarApart`), `hAg` (`C ≤ Ag`), `hHT`, `wHT` (length and cap on `|ζ| ≤ 8` of the factor germ),
`guardT`, `hB`;
(ii, start) `overlap`: the truncated product of the stage one against the Taylor polynomial of the
stage-zero window;
(iv) `hc`, `test`; (v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`, `hc1`.
The identification of the function continued by the window with `2^(−ν)·2^(rs)·Ψ` enters only
through `overlap`; that `polarModel` is `Ψ` is `PoleSumAlgebra.regular_eq_reference` (with its own
hypotheses); no factor family is constructed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded subst_bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open OffAxisTest (germTest)
open AnchorGermProduct (truncatedProduct product_length)
open ModelJoinGerms (germ_join_contradiction)
open ModelJoinProduct (productProgram product_program_at productStageBody productPathInputs
  product_wide_on_schedule product_final_germ)
open PoleSumChart (polarApart polarBounds subst_polarBounds polarRadius polarCap polarChart
  polar_chart_length polar_overlap)
open PoleSumStage (polarProgram polar_program_at polar_radius_cap pathSteps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One stage -/

/-- The inputs of the pole sum at the stage `t`, for the demand `k` of the stage `t+1` and
`p = D(t,k,x)`. -/
def polarSide (rb r0 Ru Rt : PTm 1) (ctr : PTm 2) (D : PR 3) (e F M J Ag b t k x : PTm n) :
    Fm PTm n :=
  polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr t x) e F ⋏
  polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr (succ t) x) e F ⋏
  le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag ⋏
  le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (k+two)+b)))
    (e*unit (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
  le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (k+two)+b)))
    (e*pw J (succ (inst3 degreeProgram (succ t) k x)))

/-- The inputs of the factor family `H` at the stage `t`: lengths, caps `Ah` on `|ζ| ≤ 64`, and the
change of centre with error `2^(−(k+3+b))`. -/
def factorSide (H : PTm 3) (D : PR 3) (Ah b t k x : PTm n) : Fm PTm n :=
  (length (inst3 H t (ap3 D t k x) x) ≐ succ (inst3 degreeProgram t (ap3 D t k x) x)) ⋏
  (length (inst3 H (succ t) k x) ≐ succ (inst3 degreeProgram (succ t) k x)) ⋏
  diskCap (inst3 H t (ap3 D t k x) x) (num 64) one Ah one ⋏
  diskCap (inst3 H (succ t) k x) (num 64) one Ah one ⋏
  chartOverlap (inst3 H (succ t) k x) (inst3 H t (ap3 D t k x) x) (succ (k+two)+b)

/-- The inputs of the truncated product at the stage `t`. -/
def productSide (cap : PTm 2) (D : PR 3) (Ag Ah b t k x : PTm n) : Fm PTm n :=
  le (two*(Ag+Ah)) (unit b) ⋏
  le (monus (inst3 degreeProgram t (ap3 D t k x) x+inst3 degreeProgram t (ap3 D t k x) x)
      (inst3 degreeProgram t (ap3 D t k x) x)*(Ag*Ah)*unit (succ (succ (k+two))))
    ((one*one)*unit (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
  le (monus (inst3 degreeProgram (succ t) k x+inst3 degreeProgram (succ t) k x)
      (inst3 degreeProgram (succ t) k x)*(Ag*Ah)*unit (succ (succ (k+two))))
    ((one*one)*pw (num 64) (succ (inst3 degreeProgram (succ t) k x))) ⋏
  le (Ag*Ah+one) (inst2 cap t x)

/-- The inputs of one stage for the charts of the pole sum along the path `ctr` and a factor
family `H`. -/
def polarFactorStageBody (rb r0 Ru Rt : PTm 1) (ctr : PTm 2) (H : PTm 3) (cap : PTm 2) (D : PR 3)
    (e F M J Ag Ah b t k x : PTm n) : Fm PTm n :=
  polarSide rb r0 Ru Rt ctr D e F M J Ag b t k x ⋏ factorSide H D Ah b t k x ⋏
    productSide cap D Ag Ah b t k x

/-- `(U/V)·64 ≤ e/(2F)` gives `(U/V)·(3/4) ≤ e/(2F)`. -/
theorem reach_chain (U V e F : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one))) :
    Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)) :=
  ModelJoinFactor.reach_chain U V e F reach

/-- **The stage inputs of the product from those of the pole sum and of the factor.** -/
theorem polar_factor_stage (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (H : PTm 3)
    (cap : PTm 2) (D : PR 3) (e F M U V J Ag Ah b t k x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (hstep : Γ ⊢[PRAAx] qadd (inst2 ctr t x) (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐
      inst2 ctr (succ t) x)
    (body : Γ ⊢[PRAAx] polarFactorStageBody rb r0 Ru Rt ctr H cap D e F M J Ag Ah b t k x) :
    Γ ⊢[PRAAx] productStageBody (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H cap D
      Ag Ah b t k x := by
  have mdl := body.andE₁
  have fac := body.andE₂.andE₁
  have prd := body.andE₂.andE₂
  have far := mdl.andE₁
  have far' := mdl.andE₂.andE₁
  have hA := mdl.andE₂.andE₂.andE₁
  have prec := mdl.andE₂.andE₂.andE₂.andE₁
  have prec' := mdl.andE₂.andE₂.andE₂.andE₂
  have lG : Γ ⊢[PRAAx] length
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) t (ap3 D t k x) x) ≐
      succ (inst3 degreeProgram t (ap3 D t k x) x) := by
    rw [polar_program_at]
    exact polar_chart_length _ _ _ _ _ _ _ _ _ _ _
  have lG' : Γ ⊢[PRAAx] length
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ t) k x) ≐
      succ (inst3 degreeProgram (succ t) k x) := by
    rw [polar_program_at]
    exact polar_chart_length _ _ _ _ _ _ _ _ _ _ _
  have wG : Γ ⊢[PRAAx] diskCap
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) t (ap3 D t k x) x)
      (num 64) one Ag one := by
    rw [polar_program_at]
    exact polar_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F M U V (num 64) Ag he hF hV far bnd hμ reach hA
  have wG' : Γ ⊢[PRAAx] diskCap
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ t) k x)
      (num 64) one Ag one := by
    rw [polar_program_at]
    exact polar_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F M U V (num 64) Ag he hF hV far' bnd hμ reach hA
  have ovG : Γ ⊢[PRAAx] chartOverlap
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (succ t) k x)
      (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) t (ap3 D t k x) x)
      (succ (k+two)+b) := by
    rw [polar_program_at, polar_program_at]
    exact polar_overlap _ _ _ _ _ _ _ _ _ _ _ _ _ e F M U V J (succ (k+two)+b) he hF hJ hV far far'
      bnd hstep hμ (reach_chain U V e F reach) reachJ prec prec'
  unfold productStageBody
  exact .andI (.andI lG (.andI fac.andE₁ (.andI lG' fac.andE₂.andE₁)))
    (.andI (.andI wG (.andI fac.andE₂.andE₂.andE₁ (.andI wG' fac.andE₂.andE₂.andE₂.andE₁)))
      (.andI (.andI prd.andE₁ (.andI ovG fac.andE₂.andE₂.andE₂.andE₂)) prd.andE₂))

/-! ### The positive stages of the schedule -/

/-- The inputs of the pole sum and of the factor at every stage `0 < t < T` of the backward
schedule. -/
def polarFactorPathInputs (rb r0 Ru Rt : PTm 1) (ctr : PTm 2) (H : PTm 3) (cap : PTm 2) (D : PR 3)
    (e F M J Ag Ah b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    polarFactorStageBody rb r0 Ru Rt ctr H cap D (Syn.shift e) (Syn.shift F) (Syn.shift M)
      (Syn.shift J) (Syn.shift Ag) (Syn.shift Ah) (Syn.shift b) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The inputs of the product on the schedule from those of the pole sum and of the factor.** -/
theorem product_path_of_polar (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (H : PTm 3)
    (cap : PTm 2) (D : PR 3) (e F M U V J Ag Ah b T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr T x)
    (path : Γ ⊢[PRAAx] polarFactorPathInputs rb r0 Ru Rt ctr H cap D e F M J Ag Ah b T P x) :
    Γ ⊢[PRAAx] productPathInputs (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H cap D
      Ag Ah b T P x := by
  unfold productPathInputs
  ipra_enter [hlt, hpos] with [he, hF, hV, bnd, hμ, reach, hJ, reachJ] using [subst_bounded,
    subst_polarBounds, subst_inst1, PTm.subst_num]
  exact polar_factor_stage K rb q0 r0 Ru Wu Rt Wt μ ctr H cap D (Syn.shift e) (Syn.shift F)
    (Syn.shift M) (Syn.shift U) (Syn.shift V) (Syn.shift J) (Syn.shift Ag) (Syn.shift Ah) (Syn.shift b)
    (var 0) _ (Syn.shift x) he hF hV bnd hμ reach hJ reachJ (steps.allOpen.wk.wk.impE hlt)
    ((path.allOpen.wk.wk.impE hlt).impE hpos)

/-! ### The last stage -/

/-- **The germ of the last stage** for the chart of the pole sum at `ctr(T,x)` times the factor
germ. -/
theorem polar_factor_final_germ (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (H : PTm 3)
    (e F M U V Ag Ah eT B T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (farT : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr T x) e F)
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) Ag)
    (hHT : Γ ⊢[PRAAx] length (inst3 H T P x) ≐ succ (inst3 degreeProgram T P x))
    (wHT : Γ ⊢[PRAAx] diskCap (inst3 H T P x) (num 8) one Ah one)
    (guardT : Γ ⊢[PRAAx] le (monus (inst3 degreeProgram T P x+inst3 degreeProgram T P x)
        (inst3 degreeProgram T P x)*(Ag*Ah)*unit eT) ((one*one)*unit (succ (inst3 degreeProgram T P x))))
    (hB : Γ ⊢[PRAAx] le (Ag*Ah+one) B) :
    Γ ⊢[PRAAx]
      (length (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) T P x) ≐
        succ (inst3 degreeProgram T P x)) ⋏
      canonicalCoefficients
        (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) T P x)
        (inst3 degreeProgram T P x) (succ (inst3 degreeProgram T P x)) ⋏
      diskCap (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) T P x)
        (num 4) one B one := by
  have lG : Γ ⊢[PRAAx] length (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) T P x) ≐
      succ (inst3 degreeProgram T P x) := by
    rw [polar_program_at]
    exact polar_chart_length _ _ _ _ _ _ _ _ _ _ _
  have wG : Γ ⊢[PRAAx] diskCap (inst3 (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) T P x)
      (num 8) one Ag one := by
    rw [polar_program_at]
    exact polar_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F M U V (num 8) Ag he hF hV farT bnd hμ
      (ModelJoinFactor.reach_final U V e F reach) hAg
  exact product_final_germ _ H T P x B Ag Ah eT lG hHT wG wHT guardT hB

/-! ### The endpoint -/

/-- **The node-source continuation with the germs of the weighted pole sum times a factor
family.** The hypotheses of `OffAxisTop.node_join_contradiction_germ` for the germ program
`productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H`, with `germsPos`, `hC₁`,
`hC`, `hcan`, `germ` replaced by the inputs of the pole sum and of the factor. -/
theorem pole_sum_join_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (H : PTm 3)
    (x B Q z e F Mw U V J Ag Ah b eT : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the pole sum and the factor along the path
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    (path : Γ ⊢[PRAAx] polarFactorPathInputs rb r0 Ru Rt ctr H (constantCap c) (contDemand g c) e F Mw J
      Ag Ah b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the last stage
    (farT : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (scalarAt T x) x) e F)
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F Mw) Ag)
    (hHT : Γ ⊢[PRAAx] length (inst3 H (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (wHT : Γ ⊢[PRAAx] diskCap (inst3 H (scalarAt T x) (scalarAt P x) x) (num 8) one Ah one)
    (guardT : Γ ⊢[PRAAx] le
      (monus (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x+inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
        (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)*(Ag*Ah)*unit eT)
      ((one*one)*unit (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))))
    (hB : Γ ⊢[PRAAx] le (Ag*Ah+one) B)
    -- (ii) the starting agreement: the truncated product of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 H (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    -- (iv) the phases and the off-axis test
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (test : Γ ⊢[PRAAx] germTest phase (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x) Q z B)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x)) :
    Γ ⊢[PRAAx] φ := by
  have fin := polar_factor_final_germ K rb q0 r0 Ru Wu Rt Wt μ ctr H e F Mw U V Ag Ah eT B (scalarAt T x)
    (scalarAt P x) x he hF hV bnd hμ reach farT hAg hHT wHT guardT hB
  have hC₁ : Γ ⊢[PRAAx] length
      (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) (succ zero)
        (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) := by
    rw [product_program_at]
    exact product_length _ _ _ _ _
  have ov : Γ ⊢[PRAAx] chartOverlap
      (inst3 (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) (succ zero)
        (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two) := by
    rw [product_program_at, polar_program_at]
    exact overlap
  exact germ_join_contradiction g s₀ M c T P phase
    (productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) H) x B Q z φ srcF srcG clock
    unitAtNodes scalar
    (product_wide_on_schedule _ H (constantCap c) (contDemand g c) Ag Ah b (scalarAt T x) (scalarAt P x) x
      (product_path_of_polar K rb q0 r0 Ru Wu Rt Wt μ ctr H (constantCap c) (contDemand g c) e F Mw U V J
        Ag Ah b (scalarAt T x) (scalarAt P x) x he hF hV bnd hμ reach hJ reachJ steps path))
    hC₁ ov fin.andE₁ fin.andE₂.andE₁ fin.andE₂.andE₂ hc test hu hv hw final room hT margin hc1

#print axioms polar_factor_stage
#print axioms product_path_of_polar
#print axioms polar_factor_final_germ
#print axioms pole_sum_join_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumFactor
