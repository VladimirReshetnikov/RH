import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermOverlap

/-!
# The anchored pole-sum model: the node-source continuation with the germs of `2^(−ν)·2^(rs)·Ψ(s)`

`ModelJoinTop` (section 2): the window of the stage `t` represents `2^(−ν)·2^(rs)·F(s)` in the chart
`s = σ_t − (u/v')·ζ`. In the chart `z = c_t + μ·ζ` of `PoleSumStage` (`s = z − r0`) the anchor factor
is

  `2^(−ν)·2^(rs) = Λ_t·exp(κ·ζ)`,   `Λ_t = 2^(r(c_t − r0) − ν)`,   `κ = r·ln 2·μ`.

`AnchorGermTable.anchorGerm κ d` is the germ `Σ_{j ≤ d} (κζ)^j/j!` of `exp(κζ)` (with a rational for
`ln 2` inside `κ`). The factor family is

  `anchorFamily κ lam (t,p,x) = lam(t,p,x)·anchorGerm κ(x) d(t,p,x)`,   `d = degreeProgram`,

with a free program `lam` of `(stage, demand, datum)` for the constants (rationals for `Λ_t`), and
the germ program of the anchored model is
`productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (anchorFamily κ lam)`.

What the tree has for the anchor factor, and what it lacks:

* length and canonical coefficients: `AnchorGermTable.anchor_length`, `anchor_canonical`;
* cap: `anchor_disk_cap`: `|anchorGerm κ d| ≤ 3^R` on `|ζ| ≤ ρ` if `|κ|·ρ ≤ R`, uniformly in `d`.
  Here `anchor_scaled_cap`: `|lam·anchorGerm κ d| ≤ Ah` on `|ζ| ≤ ρ` if `|lam| ≤ Λ`,
  `Λ·3^R ≤ Ah`;
* change of centre: `AnchorGermOverlap.anchor_overlap` and `AnchorGermTable.centred_overlap` compare
  two germs of the SAME degree (`anchorDegree R p`, resp. any `K`). The continuation compares the
  germ of the stage `t+1` at the low degree `d' = ⌊k/5⌋ ∸ 1` with the germ of the stage `t` at the
  degree `d`. This mixed-degree change of centre,

      `chartOverlap (lam'·anchorGerm κ d') (lam·anchorGerm κ d) (k + 3 + b)`,

  is NOT in the tree; it is the third component of `anchorSide` and remains a hypothesis. The
  expected derivation (not carried out) combines `anchor_overlap` at a common degree
  `K = anchorDegree R p`, two applications of `AnchorGermTable.anchor_truncation` (tails of the
  shape `2·(|κ|/8)^(d'+1)/(d'+1)!` at the new centre and `2·(5|κ|/8)^(d+1)/(d+1)!` at the old one),
  and a compatibility hypothesis on the constants, `lam'` against `lam·E_K(κ/2)`
  (`E_K(κ/2) = AnchorGermOverlap.stepConstant κ K`).

Proved here, for arbitrary terms:

* `anchor_family_at`, `anchor_scaled_length`, `anchor_scaled_cap`;
* `anchorSide`: at one stage, `|lam(t,p,x)| ≤ Λ`, `|lam(t+1,k,x)| ≤ Λ` and the mixed-degree change
  of centre; `factor_side_of_anchor`: with `|κ| ≤ Uk/Vk`, `(Uk/Vk)·64 ≤ R`, `Λ·3^R ≤ Ah` it gives
  `PoleSumFactor.factorSide (anchorFamily κ lam) … Ah …`;
* `anchoredStageBody`, `anchored_stage`, `anchoredPathInputs`, `factor_path_of_anchored`: the stage
  and path inputs of `PoleSumFactor` for the anchor family;
* `anchored_pole_sum_join_contradiction`: **the endpoint for the anchored pole-sum model.**

Not proved here (the complete list of hypotheses of `anchored_pole_sum_join_contradiction`):
(i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar`, unchanged;
(ii, pole sum) `he`, `hF`, `hV`; `bnd` (`polarBounds`: `|Wt_i|, |Wu_i|, |K|, |q0| ≤ Mw`); `hμ`, `reach`
(`(U/V)·64 ≤ e/(2F)`), `hJ`, `reachJ`; `steps` (`PoleSumStage.join_steps` on the stage path);
(ii, anchor) `hVk`, `hκ` (`|κ| ≤ Uk/Vk`), `reachκ` (`(Uk/Vk)·64 ≤ R`), `hAh` (`Λ·3^R ≤ Ah`);
(ii, stages) `path` (`anchoredPathInputs`: at every stage `0 < t < T`, `PoleSumFactor.polarSide`
(the separations `e/F` of the two centres from the roots, `β` and `s = 0`; `C ≤ Ag`; the two
degree relations), `anchorSide`, `PoleSumFactor.productSide`); at the last stage `farT`, `hAg`,
`hlamT` (`|lam(T,P,x)| ≤ Λ`), `guardT`, `hB`;
(ii, start) `overlap`: the truncated product of the stage one against the Taylor polynomial of the
stage-zero window;
(iv) `hc`, `test`; (v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`, `hc1`.
No relation between `κ`, `lam` and the anchor `2^r b` of the grid is proved or assumed: the constants
enter through `overlap` and through the change of centre in `anchorSide`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_length evaluation_linearity)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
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
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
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
open WideTransformCharts (onDatum on_datum)
open AnchorGermTable (anchorGerm subst_anchorGerm anchor_length anchor_disk_cap)
open AnchorGermProduct (truncatedProduct)
open PoleSumChart (polarApart polarBounds polarCap polarChart)
open PoleSumStage (pathSteps)
open PoleSumFactor (polarSide factorSide productSide polarFactorStageBody polarFactorPathInputs
  pole_sum_join_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The anchor family -/

/-- The germs of the anchor factor: the constant `lam(t,p,x)` times the germ of `exp(κ(x)·ζ)` of the
degree of the continuation. -/
def anchorFamily (κ : PTm 1) (lam : PTm 3) : PTm 3 :=
  scaled (anchorGerm (onDatum κ) degreeProgram) lam

theorem anchor_family_at (κ : PTm 1) (lam : PTm 3) (t p x : PTm n) :
    inst3 (anchorFamily κ lam) t p x =
      scaled (anchorGerm (inst1 κ x) (inst3 degreeProgram t p x)) (inst3 lam t p x) := by
  simp only [anchorFamily, inst3, subst_scaled, subst_anchorGerm]
  simp only [← inst3.eq_1, on_datum]

theorem anchor_scaled_length (κ K lam : PTm n) :
    Γ ⊢[PRAAx] length (scaled (anchorGerm κ K) lam) ≐ succ K :=
  (scaled_length _ _).eqTrans (anchor_length κ K)

theorem anchor_scaled_cap_point (κ K lam ρ U V R Λ Ah w : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hκ : Γ ⊢[PRAAx] bounded κ U V) (reach : Γ ⊢[PRAAx] le (U*ρ) (R*(V*one)))
    (hlam : Γ ⊢[PRAAx] bounded lam Λ one) (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) R) Ah)
    (hw : Γ ⊢[PRAAx] bounded w ρ one) :
    Γ ⊢[PRAAx] bounded (evaluate (scaled (anchorGerm κ K) lam) w) Ah one :=
  bound_congr (evaluation_linearity _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono_one hAh
      (bounded_product_one_left (le_refl one) hlam
        (disk_cap_at _ _ _ _ _ w (anchor_disk_cap κ K ρ one U V R (le_refl one) hV hκ reach) hw)))

/-- **The cap of a scaled anchor germ**: `|lam·anchorGerm κ K| ≤ Ah` on `|ζ| ≤ ρ`, if `|κ|·ρ ≤ R`,
`|lam| ≤ Λ` and `Λ·3^R ≤ Ah`; uniform in the degree `K`. -/
theorem anchor_scaled_cap (κ K lam ρ U V R Λ Ah : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hκ : Γ ⊢[PRAAx] bounded κ U V) (reach : Γ ⊢[PRAAx] le (U*ρ) (R*(V*one)))
    (hlam : Γ ⊢[PRAAx] bounded lam Λ one) (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) R) Ah) :
    Γ ⊢[PRAAx] diskCap (scaled (anchorGerm κ K) lam) ρ one Ah one := by
  unfold diskCap
  ipra_enter [hz] with [hV, hκ, reach, hlam, hAh] using [subst_scaled, subst_anchorGerm, subst_bounded,
    PTm.subst_num]
  exact anchor_scaled_cap_point _ _ _ _ _ _ _ _ _ (var 0) hV hκ reach hlam hAh hz

/-! ### One stage -/

/-- The inputs of the anchor family at the stage `t`, for the demand `k` of the stage `t+1` and
`p = D(t,k,x)`: the bounds of the two constants and the mixed-degree change of centre with error
`2^(−(k+3+b))`. -/
def anchorSide (κ : PTm 1) (lam : PTm 3) (D : PR 3) (Λ b t k x : PTm n) : Fm PTm n :=
  bounded (inst3 lam t (ap3 D t k x) x) Λ one ⋏
  bounded (inst3 lam (succ t) k x) Λ one ⋏
  chartOverlap (inst3 (anchorFamily κ lam) (succ t) k x) (inst3 (anchorFamily κ lam) t (ap3 D t k x) x)
    (succ (k+two)+b)

/-- **The factor inputs of the anchor family**: lengths and caps on `|ζ| ≤ 64` are discharged. -/
theorem factor_side_of_anchor (κ : PTm 1) (lam : PTm 3) (D : PR 3) (Uk Vk R Λ Ah b t k x : PTm n)
    (hVk : Γ ⊢[PRAAx] le one Vk) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (R*(Vk*one)))
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) R) Ah)
    (side : Γ ⊢[PRAAx] anchorSide κ lam D Λ b t k x) :
    Γ ⊢[PRAAx] factorSide (anchorFamily κ lam) D Ah b t k x := by
  have l1 : Γ ⊢[PRAAx] length (inst3 (anchorFamily κ lam) t (ap3 D t k x) x) ≐
      succ (inst3 degreeProgram t (ap3 D t k x) x) := by
    rw [anchor_family_at]
    exact anchor_scaled_length _ _ _
  have l2 : Γ ⊢[PRAAx] length (inst3 (anchorFamily κ lam) (succ t) k x) ≐
      succ (inst3 degreeProgram (succ t) k x) := by
    rw [anchor_family_at]
    exact anchor_scaled_length _ _ _
  have c1 : Γ ⊢[PRAAx] diskCap (inst3 (anchorFamily κ lam) t (ap3 D t k x) x) (num 64) one Ah one := by
    rw [anchor_family_at]
    exact anchor_scaled_cap _ _ _ (num 64) Uk Vk R Λ Ah hVk hκ reachκ side.andE₁ hAh
  have c2 : Γ ⊢[PRAAx] diskCap (inst3 (anchorFamily κ lam) (succ t) k x) (num 64) one Ah one := by
    rw [anchor_family_at]
    exact anchor_scaled_cap _ _ _ (num 64) Uk Vk R Λ Ah hVk hκ reachκ side.andE₂.andE₁ hAh
  unfold factorSide
  exact .andI l1 (.andI l2 (.andI c1 (.andI c2 side.andE₂.andE₂)))

/-- The inputs of one stage for the anchored pole-sum model. -/
def anchoredStageBody (rb r0 Ru Rt κ : PTm 1) (ctr : PTm 2) (lam : PTm 3) (cap : PTm 2) (D : PR 3)
    (e F M J Ag Ah Λ b t k x : PTm n) : Fm PTm n :=
  polarSide rb r0 Ru Rt ctr D e F M J Ag b t k x ⋏ anchorSide κ lam D Λ b t k x ⋏
    productSide cap D Ag Ah b t k x

/-- **The stage inputs of `PoleSumFactor` for the anchor family.** -/
theorem anchored_stage (rb r0 Ru Rt κ : PTm 1) (ctr : PTm 2) (lam : PTm 3) (cap : PTm 2) (D : PR 3)
    (e F M J Ag Ah Λ b Uk Vk R t k x : PTm n)
    (hVk : Γ ⊢[PRAAx] le one Vk) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (R*(Vk*one)))
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) R) Ah)
    (body : Γ ⊢[PRAAx] anchoredStageBody rb r0 Ru Rt κ ctr lam cap D e F M J Ag Ah Λ b t k x) :
    Γ ⊢[PRAAx] polarFactorStageBody rb r0 Ru Rt ctr (anchorFamily κ lam) cap D e F M J Ag Ah b t k x := by
  unfold polarFactorStageBody
  exact .andI body.andE₁
    (.andI (factor_side_of_anchor κ lam D Uk Vk R Λ Ah b t k x hVk hκ reachκ hAh body.andE₂.andE₁)
      body.andE₂.andE₂)

/-! ### The positive stages of the schedule -/

/-- The inputs of the anchored pole-sum model at every stage `0 < t < T` of the backward
schedule. -/
def anchoredPathInputs (rb r0 Ru Rt κ : PTm 1) (ctr : PTm 2) (lam : PTm 3) (cap : PTm 2) (D : PR 3)
    (e F M J Ag Ah Λ b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    anchoredStageBody rb r0 Ru Rt κ ctr lam cap D (Syn.shift e) (Syn.shift F) (Syn.shift M)
      (Syn.shift J) (Syn.shift Ag) (Syn.shift Ah) (Syn.shift Λ) (Syn.shift b) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The path inputs of `PoleSumFactor` for the anchor family.** -/
theorem factor_path_of_anchored (rb r0 Ru Rt κ : PTm 1) (ctr : PTm 2) (lam : PTm 3) (cap : PTm 2)
    (D : PR 3) (e F M J Ag Ah Λ b Uk Vk R T P x : PTm n)
    (hVk : Γ ⊢[PRAAx] le one Vk) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (R*(Vk*one)))
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) R) Ah)
    (path : Γ ⊢[PRAAx] anchoredPathInputs rb r0 Ru Rt κ ctr lam cap D e F M J Ag Ah Λ b T P x) :
    Γ ⊢[PRAAx] polarFactorPathInputs rb r0 Ru Rt ctr (anchorFamily κ lam) cap D e F M J Ag Ah b T P x := by
  unfold polarFactorPathInputs
  ipra_enter [hlt, hpos] with [hVk, hκ, reachκ, hAh] using [subst_bounded, subst_inst1, PTm.subst_num]
  exact anchored_stage rb r0 Ru Rt κ ctr lam cap D (Syn.shift e) (Syn.shift F) (Syn.shift M)
    (Syn.shift J) (Syn.shift Ag) (Syn.shift Ah) (Syn.shift Λ) (Syn.shift b) (Syn.shift Uk) (Syn.shift Vk)
    (Syn.shift R) (var 0) _ (Syn.shift x) hVk hκ reachκ hAh ((path.allOpen.wk.wk.impE hlt).impE hpos)

/-! ### The endpoint -/

/-- **The node-source continuation with the germs of the anchored pole-sum model.** The hypotheses
of `OffAxisTop.node_join_contradiction_germ` for the germ program
`productProgram (polarProgram K rb q0 r0 Ru Wu Rt Wt μ ctr degreeProgram) (anchorFamily κ lam)`, with
`germsPos`, `hC₁`, `hC`, `hcan`, `germ` replaced by the inputs of the pole sum and of the anchor
family. -/
theorem anchored_pole_sum_join_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (x B Q z e F Mw U V J Ag Ah b eT Uk Vk R Λ : PTm n) (φ : Fm PTm n)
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
    (hVk : Γ ⊢[PRAAx] le one Vk) (hκ : Γ ⊢[PRAAx] bounded (inst1 κ x) Uk Vk)
    (reachκ : Γ ⊢[PRAAx] le (Uk*num 64) (R*(Vk*one)))
    (hAh : Γ ⊢[PRAAx] le (Λ*pw (num 3) R) Ah)
    -- (ii) the stages
    (path : Γ ⊢[PRAAx] anchoredPathInputs rb r0 Ru Rt κ ctr lam (constantCap c) (contDemand g c) e F Mw J
      Ag Ah Λ b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the last stage
    (farT : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (scalarAt T x) x) e F)
    (hAg : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F Mw) Ag)
    (hlamT : Γ ⊢[PRAAx] bounded (inst3 lam (scalarAt T x) (scalarAt P x) x) Λ one)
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
        (inst3 (anchorFamily κ lam) (succ zero) (nodeStageOne g c T P x) x)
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
  have hHT : Γ ⊢[PRAAx] length (inst3 (anchorFamily κ lam) (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x) := by
    rw [anchor_family_at]
    exact anchor_scaled_length _ _ _
  have wHT : Γ ⊢[PRAAx] diskCap (inst3 (anchorFamily κ lam) (scalarAt T x) (scalarAt P x) x)
      (num 8) one Ah one := by
    rw [anchor_family_at]
    exact anchor_scaled_cap _ _ _ (num 8) Uk Vk R Λ Ah hVk hκ
      (le_trans (le_of_eq_add (d := Uk*num 56) (by ipra_ring)) reachκ) hlamT hAh
  exact pole_sum_join_contradiction g s₀ M c T P phase K rb q0 r0 Ru Wu Rt Wt μ ctr (anchorFamily κ lam)
    x B Q z e F Mw U V J Ag Ah b eT φ srcF srcG clock unitAtNodes scalar he hF hV bnd hμ reach hJ reachJ
    steps
    (factor_path_of_anchored rb r0 Ru Rt κ ctr lam (constantCap c) (contDemand g c) e F Mw J Ag Ah Λ b
      Uk Vk R (scalarAt T x) (scalarAt P x) x hVk hκ reachκ hAh path)
    farT hAg hHT wHT guardT hB overlap hc test hu hv hw final room hT margin hc1

#print axioms anchor_scaled_cap
#print axioms factor_side_of_anchor
#print axioms factor_path_of_anchored
#print axioms anchored_pole_sum_join_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumAnchor
