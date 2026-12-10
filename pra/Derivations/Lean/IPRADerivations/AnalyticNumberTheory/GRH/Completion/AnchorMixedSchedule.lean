import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorMixedScalars

/-!
# The anchor side of the anchored pole-sum model along the stage path

`PoleSumAnchor.anchorSide κ lam D Λ b t k x` asks, at the stage `t` and for the demand `k` of the
stage `t+1`: `|lam(t,D(t,k,x),x)| ≤ Λ`, `|lam(t+1,k,x)| ≤ Λ`, and the mixed-degree change of centre

  `chartOverlap (lam(t+1,k,x)·anchorGerm κ d') (lam(t,D(t,k,x),x)·anchorGerm κ d) (k+3+b)`,

`d' = ⌊k/5⌋ ∸ 1`, `d = ⌊D(t,k,x)/5⌋ ∸ 1`. Here `lam = AnchorMixedScalars.scheduleScalar κ lam0 Rk pk`
(`lam0(x)·st(x)^t`, `st = E_K(κ/2)`, `K = anchorDegree R q`, `R = Rk(x)`, `q = pk(x)`), for which the
constants of consecutive stages are exactly compatible, and the change of centre is
`AnchorMixedTail.mixed_overlap_of_tails`.

* `anchorGuards Rk pk D Uk Vk Λ b t k x`: the relations between the demand, the degrees and the size
  of `κ` at one stage, with `e = k+3+b`, `|κ| ≤ Uk/Vk`:

      `d' ≤ K`,   `d ≤ K`,   `2·Uk ≤ 8Vk·(d'+2)`,   `2·10Uk ≤ 16Vk·(d+2)`,
      `2·Uk^(d'+1)·Λ·2^(e+2) ≤ (8Vk)^(d'+1)·(d'+1)!`,
      `2·(10Uk)^(d+1)·Λ·2^(e+2) ≤ (16Vk)^(d+1)·(d+1)!`,
      `Λ·2^(e+2) ≤ 2^q`;

* `anchor_side_at_stage`: `anchorSide` (all three components) at one stage `t < T` from
  `anchorGuards` and the global hypotheses `1 ≤ R`, `1 ≤ Vk`, `|κ| ≤ Uk/Vk`, `(Uk/Vk)·64 ≤ R`,
  `1 ≤ Λ`, `1 ≤ L`, `|lam0| ≤ Λ0`, `|st| ≤ L`, `Λ0·L^T ≤ Λ`;
* `anchorGuardPath`, `anchor_side_of_schedule`: **`anchorSide` at every stage `0 < t < T` of the
  backward schedule**, from `anchorGuards` at these stages and the global hypotheses;
* `scheduledPathInputs`, `anchored_path_of_schedule`: `PoleSumAnchor.anchoredPathInputs` from
  `polarSide`, `anchorGuards`, `productSide` at every stage;
* `scheduled_pole_sum_join_contradiction`: **the endpoint
  `PoleSumAnchor.anchored_pole_sum_join_contradiction` with `anchorSide` and `hlamT` discharged.**

Not proved here (the complete list of hypotheses of `scheduled_pole_sum_join_contradiction`): those
of `PoleSumAnchor.anchored_pole_sum_join_contradiction` with `lam = scheduleScalar κ lam0 Rk pk`,
`R = Rk(x)`, without `hlamT`, and with `path` replaced by `scheduledPathInputs` (`polarSide`,
`anchorGuards`, `productSide` at every stage `0 < t < T`); and the new global hypotheses `hR`
(`1 ≤ R`), `hΛ1` (`1 ≤ Λ`), `hL1` (`1 ≤ L`), `h0` (`|lam0(x)| ≤ Λ0`), `hL` (`|st| ≤ L`; with
`L = 3^R` it is `AnchorMixedScalars.step_constant_cap`), `hΛ` (`Λ0·L^T ≤ Λ`). The seven relations of
`anchorGuards` are not derived from the schedule: they hold when the demands are large against
`|κ|`, `log Λ` and `b`, and `q`, `K` exceed the largest demand; this is not proved. The starting
agreement `overlap`, which ties `lam0` and `κ` to the window of the stage zero, is unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorMixedSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded subst_bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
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
open AnchorGermProduct (truncatedProduct)
open AnchorGermOverlap (stepConstant anchorDegree subst_stepConstant subst_anchorDegree)
open PoleSumChart (polarApart polarBounds polarCap polarChart)
open PoleSumStage (pathSteps)
open PoleSumFactor (polarSide productSide)
open PoleSumAnchor (anchorFamily anchor_family_at anchorSide anchoredStageBody anchoredPathInputs
  anchored_pole_sum_join_contradiction)
open AnchorMixedTail (mixed_overlap_of_tails)
open AnchorMixedScalars (scheduleScalar schedule_scalar_at schedule_scalar_step schedule_scalar_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One stage -/

/-- The relations between the demand `k` of the stage `t+1`, the two degrees and the size of `κ`
that the mixed-degree change of centre uses (`e = k+3+b`, `K = anchorDegree Rk(x) pk(x)`). -/
def anchorGuards (Rk pk : PTm 1) (D : PR 3) (Uk Vk Λ b t k x : PTm n) : Fm PTm n :=
  le (inst3 degreeProgram (succ t) k x) (anchorDegree (inst1 Rk x) (inst1 pk x)) ⋏
  le (inst3 degreeProgram t (ap3 D t k x) x) (anchorDegree (inst1 Rk x) (inst1 pk x)) ⋏
  le (two*(Uk*one)) ((Vk*num 8)*succ (succ (inst3 degreeProgram (succ t) k x))) ⋏
  le (two*(Uk*num 10)) ((Vk*num 16)*succ (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
  le (two*pw (Uk*one) (succ (inst3 degreeProgram (succ t) k x))*(Λ*unit (succ (succ (succ (k+two)+b)))))
    (pw (Vk*num 8) (succ (inst3 degreeProgram (succ t) k x))*
      Products.fact (succ (inst3 degreeProgram (succ t) k x))) ⋏
  le (two*pw (Uk*num 10) (succ (inst3 degreeProgram t (ap3 D t k x) x))*
      (Λ*unit (succ (succ (succ (k+two)+b)))))
    (pw (Vk*num 16) (succ (inst3 degreeProgram t (ap3 D t k x) x))*
      Products.fact (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
  le (Λ*unit (succ (succ (succ (k+two)+b)))) (unit (inst1 pk x))

/-- `|κ| ≤ Uk/Vk` and `(Uk/Vk)·64 ≤ R` give `|κ| ≤ R`. -/
theorem rate_bound (κ Uk Vk R : PTm n) (hVk : Γ ⊢[PRAAx] le one Vk)
    (hκ : Γ ⊢[PRAAx] bounded κ Uk Vk) (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (R*(Vk*one))) :
    Γ ⊢[PRAAx] bounded κ R one :=
  bounded_radius_mono κ Uk Vk R one hVk (le_refl one)
    (le_congr (.eqRefl _) (by ipra_ring)
      (le_trans (le_of_eq_add (d := Uk*num 63) (by ipra_ring)) reachκ)) hκ

/-- **The anchor side at one stage** `t < T`, for the constants `lam0(x)·st(x)^t`. -/
theorem anchor_side_at_stage (κ lam0 Rk pk : PTm 1) (D : PR 3) (Uk Vk Λ0 L Λ b T t k x : PTm n)
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hVk : Γ ⊢[PRAAx] le one Vk)
    (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hΛ1 : Γ ⊢[PRAAx] le one Λ) (hL1 : Γ ⊢[PRAAx] le one L)
    (h0 : Γ ⊢[PRAAx] bounded (inst1 lam0 x) Λ0 one)
    (hL : Γ ⊢[PRAAx] bounded (stepConstant (inst1 κ x) (anchorDegree (inst1 Rk x) (inst1 pk x))) L one)
    (hΛ : Γ ⊢[PRAAx] le (Λ0*pw L T) Λ) (ht : Γ ⊢[PRAAx] lt t T)
    (guards : Γ ⊢[PRAAx] anchorGuards Rk pk D Uk Vk Λ b t k x) :
    Γ ⊢[PRAAx] anchorSide κ (scheduleScalar κ lam0 Rk pk) D Λ b t k x := by
  have hκR := rate_bound _ _ _ _ hVk hκ reachκ
  have b1 := schedule_scalar_bound (inst1 lam0 x) _ Λ0 L T Λ t hL1 h0 hL (le_of_lt ht) hΛ
  have b2 := schedule_scalar_bound (inst1 lam0 x) _ Λ0 L T Λ (succ t) hL1 h0 hL ht hΛ
  unfold anchorGuards at guards
  unfold anchorSide
  simp only [anchor_family_at, schedule_scalar_at]
  exact .andI b1 (.andI b2
    (mixed_overlap_of_tails (inst1 κ x) _ _ _ _ Λ (inst1 Rk x) Uk Vk _ (inst1 pk x) hR hκR hVk hκ hΛ1
      b2 b1 (schedule_scalar_step _ _ t) guards.andE₁ guards.andE₂.andE₁ guards.andE₂.andE₂.andE₁
      guards.andE₂.andE₂.andE₂.andE₁ guards.andE₂.andE₂.andE₂.andE₂.andE₁
      guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))

/-! ### The positive stages of the schedule -/

/-- `anchorGuards` at every stage `0 < t < T` of the backward schedule. -/
def anchorGuardPath (Rk pk : PTm 1) (D : PR 3) (Uk Vk Λ b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    anchorGuards Rk pk D (Syn.shift Uk) (Syn.shift Vk) (Syn.shift Λ) (Syn.shift b) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- `anchorSide` at every stage `0 < t < T` of the backward schedule. -/
def anchorSidePath (κ : PTm 1) (lam : PTm 3) (D : PR 3) (Λ b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    anchorSide κ lam D (Syn.shift Λ) (Syn.shift b) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The anchor side along the stage path.** -/
theorem anchor_side_of_schedule (κ lam0 Rk pk : PTm 1) (D : PR 3) (Uk Vk Λ0 L Λ b T P x : PTm n)
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hVk : Γ ⊢[PRAAx] le one Vk)
    (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hΛ1 : Γ ⊢[PRAAx] le one Λ) (hL1 : Γ ⊢[PRAAx] le one L)
    (h0 : Γ ⊢[PRAAx] bounded (inst1 lam0 x) Λ0 one)
    (hL : Γ ⊢[PRAAx] bounded (stepConstant (inst1 κ x) (anchorDegree (inst1 Rk x) (inst1 pk x))) L one)
    (hΛ : Γ ⊢[PRAAx] le (Λ0*pw L T) Λ)
    (guards : Γ ⊢[PRAAx] anchorGuardPath Rk pk D Uk Vk Λ b T P x) :
    Γ ⊢[PRAAx] anchorSidePath κ (scheduleScalar κ lam0 Rk pk) D Λ b T P x := by
  unfold anchorSidePath
  ipra_enter [hlt, hpos] with [hR, hVk, hκ, reachκ, hΛ1, hL1, h0, hL, hΛ] using [subst_bounded,
    subst_inst1, PTm.subst_num, subst_stepConstant, subst_anchorDegree]
  exact anchor_side_at_stage κ lam0 Rk pk D _ _ _ _ _ _ _ (var 0) _ (Syn.shift x) hR hVk hκ reachκ hΛ1
    hL1 h0 hL hΛ hlt ((guards.allOpen.wk.wk.impE hlt).impE hpos)

/-- The inputs of the anchored pole-sum model at every stage `0 < t < T`, with the anchor side
replaced by `anchorGuards`. -/
def scheduledPathInputs (rb r0 Ru Rt Rk pk : PTm 1) (ctr : PTm 2) (cap : PTm 2) (D : PR 3)
    (e F M J Ag Ah Uk Vk Λ b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    (polarSide rb r0 Ru Rt ctr D (Syn.shift e) (Syn.shift F) (Syn.shift M) (Syn.shift J) (Syn.shift Ag)
        (Syn.shift b) (var 0)
        (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      anchorGuards Rk pk D (Syn.shift Uk) (Syn.shift Vk) (Syn.shift Λ) (Syn.shift b) (var 0)
        (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      productSide cap D (Syn.shift Ag) (Syn.shift Ah) (Syn.shift b) (var 0)
        (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))

/-- **The path inputs of `PoleSumAnchor` for the constants `lam0(x)·st(x)^t`.** -/
theorem anchored_path_of_schedule (rb r0 Ru Rt κ lam0 Rk pk : PTm 1) (ctr : PTm 2) (cap : PTm 2)
    (D : PR 3) (e F M J Ag Ah Uk Vk Λ0 L Λ b T P x : PTm n)
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x)) (hVk : Γ ⊢[PRAAx] le one Vk)
    (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hΛ1 : Γ ⊢[PRAAx] le one Λ) (hL1 : Γ ⊢[PRAAx] le one L)
    (h0 : Γ ⊢[PRAAx] bounded (inst1 lam0 x) Λ0 one)
    (hL : Γ ⊢[PRAAx] bounded (stepConstant (inst1 κ x) (anchorDegree (inst1 Rk x) (inst1 pk x))) L one)
    (hΛ : Γ ⊢[PRAAx] le (Λ0*pw L T) Λ)
    (path : Γ ⊢[PRAAx] scheduledPathInputs rb r0 Ru Rt Rk pk ctr cap D e F M J Ag Ah Uk Vk Λ b T P x) :
    Γ ⊢[PRAAx] anchoredPathInputs rb r0 Ru Rt κ ctr (scheduleScalar κ lam0 Rk pk) cap D e F M J Ag Ah Λ
      b T P x := by
  unfold anchoredPathInputs
  ipra_enter [hlt, hpos] with [hR, hVk, hκ, reachκ, hΛ1, hL1, h0, hL, hΛ] using [subst_bounded,
    subst_inst1, PTm.subst_num, subst_stepConstant, subst_anchorDegree]
  have body := (path.allOpen.wk.wk.impE hlt).impE hpos
  unfold anchoredStageBody
  exact .andI body.andE₁
    (.andI (anchor_side_at_stage κ lam0 Rk pk D _ _ _ _ _ _ _ (var 0) _ (Syn.shift x) hR hVk hκ reachκ
      hΛ1 hL1 h0 hL hΛ hlt body.andE₂.andE₁) body.andE₂.andE₂)

/-! ### The endpoint -/

/-- **The node-source continuation with the germs of the anchored pole-sum model and the constants
`lam0(x)·st(x)^t`.** The hypotheses of `PoleSumAnchor.anchored_pole_sum_join_contradiction` with the
anchor side of every stage replaced by `anchorGuards`, and `hlamT` discharged. -/
theorem scheduled_pole_sum_join_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1)
    (phase : PTm 2) (K rb q0 r0 Ru Wu Rt Wt μ κ lam0 Rk pk : PTm 1) (ctr : PTm 2)
    (x B Q z e F Mw U V J Ag Ah b eT Uk Vk Λ0 L Λ : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the pole sum
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) Mw)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    -- (ii) the anchor factor
    (hR : Γ ⊢[PRAAx] le one (inst1 Rk x))
    (hVk : Γ ⊢[PRAAx] le one Vk) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (inst1 Rk x*(Vk*one)))
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) (inst1 Rk x)) Ah)
    -- (ii) the constants of the anchor factor
    (hΛ1 : Γ ⊢[PRAAx] le one Λ) (hL1 : Γ ⊢[PRAAx] le one L)
    (h0 : Γ ⊢[PRAAx] bounded (inst1 lam0 x) Λ0 one)
    (hL : Γ ⊢[PRAAx] bounded (stepConstant (inst1 κ x) (anchorDegree (inst1 Rk x) (inst1 pk x))) L one)
    (hΛ : Γ ⊢[PRAAx] le (Λ0*pw L (scalarAt T x)) Λ)
    -- (ii) the stages
    (path : Γ ⊢[PRAAx] scheduledPathInputs rb r0 Ru Rt Rk pk ctr (constantCap c) (contDemand g c) e F Mw
      J Ag Ah Uk Vk Λ b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the last stage
    (farT : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (scalarAt T x) x) e F)
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F Mw) Ag)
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
        (inst3 (anchorFamily κ (scheduleScalar κ lam0 Rk pk)) (succ zero) (nodeStageOne g c T P x) x)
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
  have hlamT : Γ ⊢[PRAAx] bounded
      (inst3 (scheduleScalar κ lam0 Rk pk) (scalarAt T x) (scalarAt P x) x) Λ one := by
    rw [schedule_scalar_at]
    exact schedule_scalar_bound (inst1 lam0 x) _ Λ0 L (scalarAt T x) Λ (scalarAt T x) hL1 h0 hL
      (le_refl _) hΛ
  exact anchored_pole_sum_join_contradiction g s₀ M c T P phase K rb q0 r0 Ru Wu Rt Wt μ κ ctr
    (scheduleScalar κ lam0 Rk pk) x B Q z e F Mw U V J Ag Ah b eT Uk Vk (inst1 Rk x) Λ φ srcF srcG clock
    unitAtNodes scalar he hF hV bnd hμ reach hJ reachJ steps hVk hκ reachκ hAh
    (anchored_path_of_schedule rb r0 Ru Rt κ lam0 Rk pk ctr (constantCap c) (contDemand g c) e F Mw J Ag
      Ah Uk Vk Λ0 L Λ b (scalarAt T x) (scalarAt P x) x hR hVk hκ reachκ hΛ1 hL1 h0 hL hΛ path)
    farT hAg hlamT guardT hB overlap hc test hu hv hw final room hT margin hc1

#print axioms anchor_side_at_stage
#print axioms anchor_side_of_schedule
#print axioms anchored_path_of_schedule
#print axioms scheduled_pole_sum_join_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorMixedSchedule
