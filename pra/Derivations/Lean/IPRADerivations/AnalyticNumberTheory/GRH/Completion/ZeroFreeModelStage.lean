import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermAgreement

/-!
# The charts of the model without partial fractions at `s = 0` as a base germ program

Notation of `ZeroFreeModelChart`: `zeroFreeChart K rb κ r0 Ru Wu Rt Wt c μ d` is the chart of degree
`d` at the centre `c` of

  `Ψ(z) = K/(z − rb) + κ/(z − r0) + (1/(z − r0))·(Σ_t Wt_i/(z − Rt_i) + Σ_u Wu_i/(z − Ru_i))`.

Notation of `HeadGermStage`: a base germ program `G` of `(stage, demand, datum)` enters the headed
model program `productProgram (headedFactor G Hp Hm) H` through `baseSide G D Ag b t k x`: the
lengths of `G(t,p,x)`, `G(t+1,k,x)` (`p = D(t,k,x)`), caps `Ag` on `|ζ| ≤ 64`, and the change of
centre with error `2^-(k+4+b)`.

* `zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ c Dg`, with `zero_free_program_at`: the family of the
  charts along a path of centres `c(t,x)` with the step vector `μ(x)`;
* `zeroFreeSide`: the hypotheses on the path at one stage `t`, for the demand `k` of the stage
  `t+1`, `d = degree(t,p,x)`, `d' = degree(t+1,k,x)`, `E = k + 4 + b`, `A = polarRadius`,
  `C = polarCap`:
  - `polarApart` of `c(t,x)` and of `c(t+1,x)` (distance `e/F` from the roots, from `rb`, from `r0`);
  - `|c(t,x) − r0| ≥ e₀/F₀`, `|c(t+1,x) − r0| ≥ e₀/F₀`;
  - `C ≤ AR`, `2(A0 + AR) ≤ 2^kb`;
  - `A·2^(E+kb+3) ≤ e·2^(d+1)`, `A·2^(E+kb+3) ≤ e·J^(d'+1)`,
    `M·2F₀·2^(E+kb+3) ≤ e₀·2^(d+1)`, `M·2F₀·2^(E+kb+3) ≤ e₀·J^(d'+1)`;
  - `d'·A0·AR·2^(E+3) ≤ 128^(d'+1)`, `d·A0·AR·2^(E+3) ≤ 2^(d+1)`;
* `zero_free_base_side`: **`baseSide (zeroFreeProgram …) D Ag b t k x`** from `zeroFreeSide`, the step
  and the global hypotheses;
* `headedZeroFreePathInputs`, `headed_zero_free_path`: the same at every stage `0 < t < T` of the
  backward schedule, in the form `HeadGermStage.headedPathInputs` asked by
  `HeadGermAgreement.headed_agreement`;
* `headed_zero_free_agreement`: `HeadGermAgreement.headed_agreement` for this base program: the
  analogue of `HeadGermAgreement.headed_pole_sum_agreement`, with the same hypotheses on the node
  source, the halves, the factor family, the product and the start (the starting `overlap` is
  stated with the chart `zeroFreeChart` at the centre of the stage one).

Global hypotheses (none proved here): `1 ≤ e, F, e₀, F₀, V, M`, `2 ≤ J`,
`bnd : zeroFreeBounds K κ Ru Wu Rt Wt M` (`|Wt_i|, |Wu_i|, |K|, |κ| ≤ M`), `|μ| ≤ U/V`,
`(U/V)·128 ≤ e/(2F)`, `(U/V)·128 ≤ e₀/(2F₀)`, `(U/V)·(1/8) ≤ e/(J·F)`, `(U/V)·(1/8) ≤ e₀/(J·F₀)`,
`3F₀ ≤ A0`, `M·3F + M·3F₀ + 2·A0·AR ≤ Ag`, the steps `pathSteps`. Against
`HeadGermAgreement.polar_base_side`: the bound `polarBounds` (with `|q0| ≤ M`, `q0 = G(0)`, and the
weights `±(1/f)/((r0 − p)(r1 − p))`) is replaced by `zeroFreeBounds` (the constant `κ = G(1)` and the
weights `±(1/f)/(r1 − p)`); the separations of the path are unchanged, with one more separation
`e₀/F₀` of the path from `r0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded subst_bounded qsub)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (demand degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand contSlack)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open AnchorGermProduct (truncatedProduct)
open ModelJoinProduct (productProgram)
open HeadGermFactor (headedTable)
open HeadGermStage (headHalf headedFactor)
open HeadGermAgreement (headed_agreement)
open WideTransformCharts (onDatum on_datum)
open AgreementChainModel (onStage on_stage)
open PoleSumChart (polarApart polarRadius polarCap)
open PoleSumStage (pathSteps)
open PoleSumFactor (factorSide productSide)
open HeadGermStage (baseSide halfSide headedPathInputs)
open ZeroFreeModelChart (zeroFreeBounds subst_zeroFreeBounds zeroFreeChart subst_zeroFreeChart
  zero_free_chart_length zero_free_radius_cap zero_free_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The program -/

/-- **The charts along a path**, in the variables `(stage, demand, datum)`: the model data are read
at the datum, the centre at the stage and the datum, the degree is the program `Dg`. -/
def zeroFreeProgram (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (c : PTm 2) (Dg : PTm 3) : PTm 3 :=
  zeroFreeChart (onDatum K) (onDatum rb) (onDatum κ) (onDatum r0) (onDatum Ru) (onDatum Wu)
    (onDatum Rt) (onDatum Wt) (onStage c) (onDatum μ) Dg

theorem zero_free_program_at (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (c : PTm 2) (Dg : PTm 3)
    (t p x : PTm n) :
    inst3 (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ c Dg) t p x =
      zeroFreeChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 c t x) (inst1 μ x) (inst3 Dg t p x) := by
  simp only [zeroFreeProgram, inst3, subst_zeroFreeChart]
  simp only [← inst3.eq_1, on_datum, on_stage]

/-! ### One stage -/

/-- The hypotheses on the path at the stage `t`, for the demand `k` of the stage `t+1` and
`p = D(t,k,x)`: the separations of the two centres, the caps of the two factors of the product, and
the precision relations and truncation guards at the precision `k + 4 + b`. -/
def zeroFreeSide (rb r0 Ru Rt : PTm 1) (ctr : PTm 2) (D : PR 3)
    (e F e₀ F₀ M J A0 AR kb b t k x : PTm n) : Fm PTm n :=
  polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr t x) e F ⋏
  polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr (succ t) x) e F ⋏
  lower (qsub (inst2 ctr t x) (inst1 r0 x)) e₀ F₀ ⋏
  lower (qsub (inst2 ctr (succ t) x) (inst1 r0 x)) e₀ F₀ ⋏
  le (polarCap (inst1 Ru x) (inst1 Rt x) F M) AR ⋏
  le (two*(A0+AR)) (unit kb) ⋏
  le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (succ (succ (succ (k+two)+b)))+kb)))
    (e*unit (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
  le (polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (succ (succ (succ (k+two)+b)))+kb)))
    (e*pw J (succ (inst3 degreeProgram (succ t) k x))) ⋏
  le ((M*(two*F₀))*unit (succ (succ (succ (succ (succ (k+two)+b)))+kb)))
    (e₀*unit (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
  le ((M*(two*F₀))*unit (succ (succ (succ (succ (succ (k+two)+b)))+kb)))
    (e₀*pw J (succ (inst3 degreeProgram (succ t) k x))) ⋏
  le (monus (inst3 degreeProgram (succ t) k x+inst3 degreeProgram (succ t) k x)
      (inst3 degreeProgram (succ t) k x)*(A0*AR)*unit (succ (succ (succ (succ (succ (k+two)+b))))))
    ((one*one)*pw (num 128) (succ (inst3 degreeProgram (succ t) k x))) ⋏
  le (monus (inst3 degreeProgram t (ap3 D t k x) x+inst3 degreeProgram t (ap3 D t k x) x)
      (inst3 degreeProgram t (ap3 D t k x) x)*(A0*AR)*unit (succ (succ (succ (succ (succ (k+two)+b))))))
    ((one*one)*unit (succ (inst3 degreeProgram t (ap3 D t k x) x)))

/-- **The base inputs of the charts of the model without partial fractions at `s = 0`, at one
stage.** -/
theorem zero_free_base_side (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (D : PR 3)
    (e F e₀ F₀ M U V J A0 AR Ag kb b t k x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hV : Γ ⊢[PRAAx] le one V) (hM : Γ ⊢[PRAAx] le one M) (hJ : Γ ⊢[PRAAx] le two J)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*num 128*(two*F₀)) (e₀*(V*one)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (reachJ₀ : Γ ⊢[PRAAx] le (U*(J*F₀)) (e₀*(V*num 8)))
    (hA0 : Γ ⊢[PRAAx] le (one*(num 3*F₀)) A0)
    (hAg : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F₀))+two*(A0*AR)) Ag)
    (hstep : Γ ⊢[PRAAx] qadd (inst2 ctr t x) (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐
      inst2 ctr (succ t) x)
    (mdl : Γ ⊢[PRAAx] zeroFreeSide rb r0 Ru Rt ctr D e F e₀ F₀ M J A0 AR kb b t k x) :
    Γ ⊢[PRAAx] baseSide (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) D Ag b t k x := by
  have far := mdl.andE₁
  have far' := mdl.andE₂.andE₁
  have far0 := mdl.andE₂.andE₂.andE₁
  have far0' := mdl.andE₂.andE₂.andE₂.andE₁
  have hAR := mdl.andE₂.andE₂.andE₂.andE₂.andE₁
  have hB := mdl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have rest := mdl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  unfold baseSide
  simp only [zero_free_program_at]
  exact .andI (zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _)
    (.andI (zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _)
      (.andI (zero_free_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F e₀ F₀ M U V A0 AR Ag he hF he₀ hF₀ hV
          far far0 bnd hμ reach reach₀ hA0 hAR hAg)
        (.andI (zero_free_radius_cap _ _ _ _ _ _ _ _ _ _ _ e F e₀ F₀ M U V A0 AR Ag he hF he₀ hF₀ hV
            far' far0' bnd hμ reach reach₀ hA0 hAR hAg)
          (zero_free_overlap _ _ _ _ _ _ _ _ _ _ _ _ _ e F e₀ F₀ M U V J A0 AR kb
            (succ (succ (k+two)+b)) he hF he₀ hF₀ hJ hV hM far far' far0 far0' bnd hstep hμ reach
            reach₀ reachJ reachJ₀ hA0 hAR hB rest.andE₁ rest.andE₂.andE₁ rest.andE₂.andE₂.andE₁
            rest.andE₂.andE₂.andE₂.andE₁ rest.andE₂.andE₂.andE₂.andE₂.andE₁
            rest.andE₂.andE₂.andE₂.andE₂.andE₂))))

/-! ### The positive stages of the schedule -/

/-- The inputs of the headed model, with the charts of the model without partial fractions at
`s = 0` as the base, at every stage `0 < t < T` of the backward schedule. -/
def headedZeroFreePathInputs (rb r0 Ru Rt : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh : PTm 1)
    (H : PTm 3) (cap : PTm 2) (extra : PTm 3)
    (e F e₀ F₀ M J A0 AR kb Ap Am A Ah b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    (zeroFreeSide rb r0 Ru Rt ctr (demand cap extra) (Syn.shift e) (Syn.shift F) (Syn.shift e₀)
        (Syn.shift F₀) (Syn.shift M) (Syn.shift J) (Syn.shift A0) (Syn.shift AR) (Syn.shift kb)
        (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      halfSide wp ap Nh cap extra (Syn.shift Ap) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      halfSide wm am Nh cap extra (Syn.shift Am) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      factorSide H (demand cap extra) (Syn.shift Ah) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x) ⋏
      productSide cap (demand cap extra) (Syn.shift A) (Syn.shift Ah) (Syn.shift b) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))

/-- **The path inputs of the headed model for the charts of the model without partial fractions at
`s = 0`.** -/
theorem headed_zero_free_path (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2)
    (Nh : PTm 1) (H : PTm 3) (cap : PTm 2) (extra : PTm 3)
    (e F e₀ F₀ M U V J A0 AR Ag kb Ap Am A Ah b T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hV : Γ ⊢[PRAAx] le one V) (hM : Γ ⊢[PRAAx] le one M) (hJ : Γ ⊢[PRAAx] le two J)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*num 128*(two*F₀)) (e₀*(V*one)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (reachJ₀ : Γ ⊢[PRAAx] le (U*(J*F₀)) (e₀*(V*num 8)))
    (hA0 : Γ ⊢[PRAAx] le (one*(num 3*F₀)) A0)
    (hAg : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F₀))+two*(A0*AR)) Ag)
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr T x)
    (path : Γ ⊢[PRAAx] headedZeroFreePathInputs rb r0 Ru Rt ctr wp ap wm am Nh H cap extra
      e F e₀ F₀ M J A0 AR kb Ap Am A Ah b T P x) :
    Γ ⊢[PRAAx] headedPathInputs (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) wp ap wm am
      Nh H cap extra Ag Ap Am A Ah b T P x := by
  unfold headedPathInputs
  ipra_enter [hlt, hpos] with [he, hF, he₀, hF₀, hV, hM, hJ, bnd, hμ, reach, reach₀, reachJ, reachJ₀,
    hA0, hAg] using [subst_bounded, subst_zeroFreeBounds, subst_inst1, PTm.subst_num]
  have h := (path.allOpen.wk.wk.impE hlt).impE hpos
  exact .andI
    (zero_free_base_side K rb κ r0 Ru Wu Rt Wt μ ctr (demand cap extra) (Syn.shift e) (Syn.shift F)
      (Syn.shift e₀) (Syn.shift F₀) (Syn.shift M) (Syn.shift U) (Syn.shift V) (Syn.shift J)
      (Syn.shift A0) (Syn.shift AR) (Syn.shift Ag) (Syn.shift kb) (Syn.shift b) (var 0) _
      (Syn.shift x) he hF he₀ hF₀ hV hM hJ bnd hμ reach reach₀ reachJ reachJ₀ hA0 hAg
      (steps.allOpen.wk.wk.impE hlt) h.andE₁)
    h.andE₂

/-! ### The agreement -/

/-- **The agreement at the last stage for the headed model whose base is the model without partial
fractions at `s = 0`**: the window polynomial of the stage `T(x)` agrees, on the inner disk and
within `2^-(P(x) ∸ (d+1))`, with the truncated product of
`(chart of the zero-free model at the last centre) − Hp + Hm` and the factor germ
(`HeadGermAgreement.headed_agreement` with `G = zeroFreeProgram …`). -/
theorem headed_zero_free_agreement (g : Grid) (s₀ : Inputs) (Ms c T P : PTm 1)
    (K rb κ r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (wp ap wm am : PTm 2) (Nh : PTm 1) (H : PTm 3)
    (x e F e₀ F₀ M U V J A0 AR Ag kb Ap Am A Ah b : PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one Ms) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) Ms)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the model
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (he₀ : Γ ⊢[PRAAx] le one e₀) (hF₀ : Γ ⊢[PRAAx] le one F₀)
    (hV : Γ ⊢[PRAAx] le one V) (hM : Γ ⊢[PRAAx] le one M) (hJ : Γ ⊢[PRAAx] le two J)
    (bnd : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (inst1 κ x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) (e*(V*one)))
    (reach₀ : Γ ⊢[PRAAx] le (U*num 128*(two*F₀)) (e₀*(V*one)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (reachJ₀ : Γ ⊢[PRAAx] le (U*(J*F₀)) (e₀*(V*num 8)))
    (hA0 : Γ ⊢[PRAAx] le (one*(num 3*F₀)) A0)
    (hAg : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F₀))+two*(A0*AR)) Ag)
    (steps : Γ ⊢[PRAAx] pathSteps μ ctr (scalarAt T x) x)
    -- (ii) the stages
    (hA : Γ ⊢[PRAAx] le (Ag+(Am+Ap)) A)
    (path : Γ ⊢[PRAAx] headedZeroFreePathInputs rb r0 Ru Rt ctr wp ap wm am Nh H (constantCap c)
      (contSlack g c) e F e₀ F₀ M J A0 AR kb Ap Am A Ah b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the starting agreement
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (headedTable
          (zeroFreeChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
            (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
            (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
          (buffer wp ap (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
          (buffer wm am (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) (inst1 Nh x)
            (pairT (succ zero) x))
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
    Γ ⊢[PRAAx] innerAgreement
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (scalarAt T x) x))
      (inst3 (productProgram
          (headedFactor (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) (headHalf wp ap Nh)
            (headHalf wm am Nh)) H)
        (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt P x) (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))) :=
  headed_agreement g s₀ Ms c T P (zeroFreeProgram K rb κ r0 Ru Wu Rt Wt μ ctr degreeProgram) wp ap wm am
    Nh H x Ag Ap Am A Ah b srcF srcG clock unitAtNodes scalar hA
    (headed_zero_free_path K rb κ r0 Ru Wu Rt Wt μ ctr wp ap wm am Nh H (constantCap c) (contSlack g c)
      e F e₀ F₀ M U V J A0 AR Ag kb Ap Am A Ah b (scalarAt T x) (scalarAt P x) x he hF he₀ hF₀ hV hM hJ
      bnd hμ reach reach₀ reachJ reachJ₀ hA0 hAg steps path)
    (by rw [zero_free_program_at]; exact overlap)
    hu hv hw final room hT margin hc1

#print axioms zero_free_base_side
#print axioms headed_zero_free_path
#print axioms headed_zero_free_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelStage
